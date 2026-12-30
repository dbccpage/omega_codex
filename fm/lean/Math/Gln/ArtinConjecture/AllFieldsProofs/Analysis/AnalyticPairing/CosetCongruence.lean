import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.HolderOverconvergence
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.ThinOrders
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial Classical
namespace ArtinAllFieldsProofs.AnalyticPairing.ShiftOverAux
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology Circ
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers IsCont)
open Vec.OverconvergentVectorExistence (compactSubgroupGL)
set_option linter.unusedSectionVars false
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] [NeZero N] {F : Model 𝔈 K} {s : Bool}
  {G Λ : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E}
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]

structure Cong (h : ℕ) (f : GL (Fin N) K → E.𝔸 Λ) : Prop where
  zero : ∀ x ∉ Vec.cpt K N, f x = 0
  cong : ∀ e x, ∀ u ∈ lev K N (h + e), (p : E.𝔸 Λ) ^ e ∣ f (x * u) - f x

theorem Cong.cont {h} {f : GL (Fin N) K → E.𝔸 Λ} (H : Cong h f) : IsCont (E.𝕀 Λ) f :=
  HolderOverconvergence.isCont (h := h) (a := 1) H.zero (by simpa using H.cong)

theorem Cong.smul {h} {f : GL (Fin N) K → E.𝔸 Λ} (H : Cong h f) (z : E.𝔸 Λ) : Cong h fun x => z * f x :=
  ⟨fun x n => by simp [H.zero x n], fun e x u hu => by rw [← mul_sub]; exact (H.cong e x u hu).mul_left z⟩

theorem Cong.sum {h} {J : Type} (t : Finset J) {f : J → GL (Fin N) K → E.𝔸 Λ} (H : ∀ i, Cong h (f i)) : Cong h fun x => ∑ i ∈ t, f i x :=
  ⟨fun x n => Finset.sum_eq_zero fun i _ => (H i).zero x n,
    fun e x u hu => by rw [← Finset.sum_sub_distrib]; exact Finset.dvd_sum fun i _ => (H i).cong e x u hu⟩

theorem Cong.translate {h} {f : GL (Fin N) K → E.𝔸 Λ} (H : Cong h f) {a c : GL (Fin N) K} (ha : a ∈ compactSubgroupGL K N) (hc : c ∈ compactSubgroupGL K N) :
    Cong h fun x => f (a * x * c) := by
  refine ⟨fun x n => H.zero _ fun m => n ?_, fun e x u hu => ?_⟩
  · have := (compactSubgroupGL K N).mul_mem ((compactSubgroupGL K N).mul_mem (inv_mem ha) (show a * x * c ∈ compactSubgroupGL K N from m)) (inv_mem hc)
    rwa [show a⁻¹ * (a * x * c) * c⁻¹ = x by group] at this
  · show _ ∣ f (a * (x * u) * c) - f (a * x * c)
    rw [show a * (x * u) * c = a * x * c * (c⁻¹ * u * c⁻¹⁻¹) by group]
    exact H.cong e _ _ (conj_lev (inv_mem hc) hu)

theorem weights (h e : ℕ) (α : Pole p (F.Idx N)) : ∃ (T : Finset (GL (Fin N) K)) (w : GL (Fin N) K → E.𝔸 Λ),
    ∀ f : GL (Fin N) K → E.𝔸 Λ, Cong h f → mu F s S Λ f α - ∑ t ∈ T, w t * f t ∈ E.𝕀 Λ ^ e := by
  let L := lev K N (h + e)
  let q : GL (Fin N) K → GL (Fin N) K ⧸ L := QuotientGroup.mk
  have le : L ≤ compactSubgroupGL K N := fun x hx => iw_le_cptG (lev_le hx)
  have open' (c : GL (Fin N) K ⧸ L) : IsOpen (q ⁻¹' {c}) := isOpen_iff_mem_nhds.2 fun x hx => by
    refine (Overconvergence.ev_lev x (h + e)).mono ?_
    rintro _ ⟨u, hu, rfl⟩
    exact (QuotientGroup.mk_mul_of_mem x hu).trans hx
  obtain ⟨C, hC⟩ := (Vec.RationalInterpolation.isCompact_cpt (K := K) (N := N)).elim_finite_subcover (fun c => q ⁻¹' {c}) open'
    fun x _ => Set.mem_iUnion.2 ⟨q x, rfl⟩
  let ψ (t : GL (Fin N) K) : GL (Fin N) K → E.𝔸 Λ := fun x => if x ∈ Vec.cpt K N ∧ q x = q t then 1 else 0
  refine ⟨C.image Quotient.out, fun t => mu F s S Λ (ψ t) α, fun f H => ?_⟩
  have hψ (t) : Cong (h + e) (ψ t) := ⟨fun x n => if_neg fun k => n k.1, fun d x u hu => by
    have uL : u ∈ L := basis_lev.antitone (Nat.le_add_right _ d) hu
    have i₁ : x * u ∈ Vec.cpt K N ↔ x ∈ Vec.cpt K N := (compactSubgroupGL K N).mul_mem_cancel_right (le uL)
    have i₂ : q (x * u) = q x := QuotientGroup.mk_mul_of_mem x uL
    simp only [ψ, i₁, i₂, sub_self, dvd_zero]⟩
  let g : GL (Fin N) K → E.𝔸 Λ := fun x => ∑ t ∈ C.image Quotient.out, f t * ψ t x
  have hg : Cong (h + e) g := .sum _ fun t => (hψ t).smul (f t)
  have val : ∀ T : Finset (GL (Fin N) K), mu F s S Λ (fun x => ∑ t ∈ T, f t * ψ t x) α = ∑ t ∈ T, f t * mu F s S Λ (ψ t) α := by
    intro T
    induction T using Finset.cons_induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact Ideal.mem_bot.1 (mu_mem (Cong.cont (h := h) ⟨fun _ _ => rfl, fun _ _ _ _ => by simp⟩) (fun _ => Ideal.mem_bot.2 rfl) α)
    | cons t T _ ih =>
      simp only [Finset.sum_cons]
      refine (congrFun (mu_add (f := fun x => f t * ψ t x) (g := fun x => ∑ t ∈ T, f t * ψ t x)
        ((hψ t).smul _).cont (Cong.sum T fun t => (hψ t).smul (f t)).cont) α).trans ?_
      rw [Pi.add_apply, ih]
      exact congrArg (· + _) (congrFun (mu_smul (f := ψ t) (hψ t).cont (f t)) α)
  have := mu_mem (F := F) (s := s) (S := S) (MeasureScalarRules.cont_add H.cont (MeasureScalarRules.cont_smul hg.cont (-1))) (I := E.𝕀 Λ ^ e) (fun x => ?_) α
  · rw [mu_add H.cont (MeasureScalarRules.cont_smul hg.cont _), mu_smul hg.cont] at this
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul, ← sub_eq_add_neg] at this
    rw [show mu F s S Λ g α = _ from val _] at this
    simpa only [mul_comm] using this
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul, ← sub_eq_add_neg]
  by_cases m : x ∈ Vec.cpt K N
  · obtain ⟨c, hc, xc⟩ := Set.mem_iUnion₂.1 (hC m)
    have xc : q x = c := xc
    have e₁ : g x = f c.out := by
      refine (Finset.sum_eq_single c.out (fun t ht ne => ?_) fun n => absurd (Finset.mem_image_of_mem _ hc) n).trans ?_
      · obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 ht
        refine mul_eq_zero_of_right _ (if_neg fun k => ne ?_)
        exact congrArg Quotient.out ((QuotientGroup.out_eq' d).symm.trans (k.2.symm.trans xc))
      · show f c.out * ψ c.out x = _
        rw [show ψ c.out x = 1 from if_pos ⟨m, xc.trans (QuotientGroup.out_eq' c).symm⟩, mul_one]
    rw [e₁]
    obtain ⟨u, hu, rfl⟩ : ∃ u ∈ L, c.out * u = x := ⟨c.out⁻¹ * x, QuotientGroup.eq.1 ((QuotientGroup.out_eq' c).trans xc.symm), by group⟩
    exact Ideal.mem_of_dvd _ (H.cong e _ u hu) (Ideal.pow_mem_pow HolderOverconvergence.p_mem e)
  · rw [H.zero x m, hg.zero x m, sub_zero]; exact zero_mem _

theorem over_of_weakSum {J : Type} {x : J → E.𝔸 Λ} {y : E.𝔸 Λ} (h : HasAdicSumModPowers x y) {r : ℕ} (k : ∀ j, (x j).Over r r) : y.Over r r :=
  IsWeakAdicLimit.isOver (L := (atTop : Filter (Finset J))) (y := fun t => ∑ j ∈ t, x j) h (.of_forall fun t => .sum t fun j _ => k j)

theorem mu_over {J : Type} {h r : ℕ} {f : GL (Fin N) K → E.𝔸 Λ} (hf : Cong h f) {g : J → GL (Fin N) K → E.𝔸 Λ} (hg : ∀ i, Cong h (g i))
    (c : J → Iwasawa Λ G) (w : ∀ x, HasAdicSumModPowers (fun i => algebraMap _ (E.𝔸 Λ) (c i) * g i x) (f x)) {α : Pole p (F.Idx N)}
    (o : ∀ i, (mu F s S Λ (g i) α).Over r r) : (mu F s S Λ f α).Over r r := by
  refine .of_approx fun e => ?_
  obtain ⟨T, ω, hω⟩ := weights (F := F) (s := s) (S := S) (E := E) (Λ := Λ) h e α
  have ap (t) := Bdry.approx (ω t) e
  choose a m ha using ap
  obtain ⟨t, ht⟩ := ((T.eventually_all).2 fun x _ => w x e (0 + m x)).exists
  let N' := _root_.ArtinAllFields.EF.Op.Weak.weakNeighbourhood (E.I Λ) (E.T Λ) e 0
  have h₁ : ∑ x ∈ T, ω x * (f x - ∑ i ∈ t, algebraMap _ (E.𝔸 Λ) (c i) * g i x) ∈ N' :=
    sum_mem fun x hx => _root_.ArtinAllFields.EF.Op.Weak.mul_mem_nbd_of_sub_mem_pow (ha x) (ht x hx)
  have h₂ (f') (H : Cong h f') : mu F s S Λ f' α - ∑ x ∈ T, ω x * f' x ∈ N' := _root_.ArtinAllFields.EF.Op.Weak.mem_nbd_of_mem_ideal_pow (hω f' H)
  have h₃ : mu F s S Λ f α - ∑ i ∈ t, algebraMap _ (E.𝔸 Λ) (c i) * mu F s S Λ (g i) α ∈ N' := by
    have h₄ : ∑ i ∈ t, algebraMap _ (E.𝔸 Λ) (c i) * (mu F s S Λ (g i) α - ∑ x ∈ T, ω x * g i x) ∈ N' :=
      sum_mem fun i _ => by rw [← Algebra.smul_def]; exact N'.smul_mem (c i) (h₂ _ (hg i))
    have := sub_mem (add_mem (h₂ f hf) h₁) h₄
    have sw : ∑ x ∈ T, ∑ i ∈ t, ω x * (algebraMap _ (E.𝔸 Λ) (c i) * g i x) = ∑ i ∈ t, algebraMap _ (E.𝔸 Λ) (c i) * ∑ x ∈ T, ω x * g i x := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => mul_left_comm _ _ _
    convert this using 1
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum] at sw ⊢
    rw [sw]; ring
  obtain ⟨z, hz⟩ := h₃
  exact ⟨_, (Bdry.Over.sum t fun i _ => (o i).smul (c i)).add (Bdry.over_algebraMap _), by rwa [sub_sub] at hz⟩

theorem univ_over (g : G) {x : E.𝔸 Λ} {r : ℕ} (h : ((E.univ Λ g : E.𝔸 Λ) * x).Over r r) : x.Over r r := by
  have := Bdry.Over.smul h (Iwasawa.of Λ g⁻¹)
  rwa [← Edge.coe_univ, ← mul_assoc, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one, one_mul] at this

theorem over_translate {h r : ℕ} {Ω : GL (Fin N) K × GL (Fin N) K → E.𝔸 Λ}
    (zero : ∀ k ∉ Vec.cpt K N ×ˢ Vec.cpt K N, Ω k = 0)
    (cong : ∀ e k, ∀ u ∈ lev K N (h + e), ∀ v ∈ lev K N (h + e), (p : E.𝔸 Λ) ^ e ∣ Ω (k.1 * u, k.2 * v) - Ω k)
    (o : ∀ α β, (PairMeasure F S s Ω α β).Over r r) {a c d : GL (Fin N) K} (ha : a ∈ compactSubgroupGL K N) (hc : c ∈ compactSubgroupGL K N) (hd : d ∈ compactSubgroupGL K N) (α β) :
    (PairMeasure F S s (fun k => Ω (a * k.1, c * k.2 * d)) α β).Over r r := by
  have c₁ (x) : Cong h fun y => Ω (x, y) :=
    ⟨fun y n => zero _ fun m => n m.2, fun e y u hu => by simpa only [mul_one] using cong e (x, y) 1 (one_mem _) u hu⟩
  have c₂ (β) : Cong h fun x => mu F (!s) S Λ (fun y => Ω (x, y)) β := by
    refine ⟨fun x n => Ideal.mem_bot.1 (mu_mem (c₁ x).cont (fun y => Ideal.mem_bot.2 (zero _ fun m => n m.1)) β), fun e x u hu => ?_⟩
    exact HolderOverconvergence.mu_dvd (c₁ _).cont (c₁ _).cont (fun y => by simpa only [mul_one] using cong e (x, y) u hu 1 (one_mem _)) β
  have c₁' (x) : Cong h fun y => Ω (a * x, c * y * d) := (c₁ (a * x)).translate hc hd
  have c₂' : Cong h fun x => mu F (!s) S Λ (fun y => Ω (a * x, c * y * d)) β := by
    refine ⟨fun x n => Ideal.mem_bot.1 (mu_mem (c₁' x).cont (fun y => Ideal.mem_bot.2 (zero _ fun m => n ?_)) β), fun e x u hu => ?_⟩
    · show x ∈ compactSubgroupGL K N
      simpa using (compactSubgroupGL K N).mul_mem (inv_mem ha) (show a * x ∈ compactSubgroupGL K N from m.1)
    · refine HolderOverconvergence.mu_dvd (c₁' _).cont (c₁' _).cont (fun y => ?_) β
      simpa only [mul_one, mul_assoc] using cong e (a * x, c * y * d) u hu 1 (one_mem _)
  refine univ_over (S.π (c * d).det)⁻¹ ?_
  show Bdry.Over r r (_ * mu F s S Λ (fun x => mu F (!s) S Λ (fun y => Ω (a * x, c * y * d)) β) α)
  rw [← smul_eq_mul, ← Pi.smul_apply (_ : E.𝔸 Λ) (mu F s S Λ _) α, ← mu_smul c₂'.cont]
  refine mu_over (c₂'.smul _) (g := fun γ x => mu F (!s) S Λ (fun y => Ω (a * x, y)) γ)
    (fun γ => by simpa using (c₂ γ).translate ha (one_mem _)) (fun γ => algebraMap Λ _ (algebraMap (Z2 p) Λ (𝔈.mat (F.mulMat c.1 d.1) γ β)))
    (fun x => ?_) fun γ => ?_
  · have := mu_translate (F := F) (s := !s) (S := S) (c₁ (a * x)).cont c d β
    simp only [Algebra.smul_def, IsScalarTower.algebraMap_apply Λ (Iwasawa Λ G) (E.𝔸 Λ)] at this
    exact this
  · refine univ_over (S.π (a * 1).det)⁻¹ (over_of_weakSum (x := fun δ => algebraMap (Z2 p) Λ (𝔈.mat (F.mulMat a.1 (1 : GL (Fin N) K).1) δ α) •
      mu F s S Λ (fun x => mu F (!s) S Λ (fun y => Ω (x, y)) γ) δ) ?_ fun δ => ?_)
    · simpa only [mul_one] using mu_translate (F := F) (s := s) (S := S) (c₂ γ).cont a 1 α
    · rw [Algebra.smul_def, IsScalarTower.algebraMap_apply Λ (Iwasawa Λ G) (E.𝔸 Λ)]
      exact (o δ γ).smul _

theorem std_cong (𝔉 : Vec.Frame N F) : ∀ᶠ j in atTop, ∃ h : ℕ, ∀ a ∈ Vec.cpt K N, ∀ b ∈ Vec.cpt K N,
    ∀ (m : Emb p K → Fin N → Fin N → ℕ) (D : Emb p K → ℤ) (Ω : GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K),
    algebraMap _ ℂ_[p] ∘ Ω = (𝔉.U j).indicator (fun k => monom m D (a * (k.1 * k.2) * b)) →
    (∀ k ∉ Vec.cpt K N ×ˢ Vec.cpt K N, Ω k = 0) ∧
      ∀ e k, ∀ u ∈ lev K N (h + e), ∀ v ∈ lev K N (h + e), (p : NormalClosureIntegers K) ^ e ∣ Ω (k.1 * u, k.2 * v) - Ω k := by
  filter_upwards [𝔉.eventually_subgroup] with j hj
  obtain ⟨U, hU, op, -, le, -⟩ := hj
  have one : ((1 : GL (Fin N) K), (1 : GL (Fin N) K)) ∈ 𝔉.U j := by simpa using (hU 1).1 (one_mem U)
  obtain ⟨⟨h₁, h₂⟩, -, hh⟩ := (basis_lev.toHasBasis.prod_nhds basis_lev.toHasBasis).mem_iff.1 (op.mem_nhds one)
  refine ⟨h₁ + h₂, fun a ha b hb m D Ω hΩ => ?_⟩
  have eq (k) : algebraMap (NormalClosureIntegers K) ℂ_[p] (Ω k) = (𝔉.U j).indicator (fun k => monom m D (a * (k.1 * k.2) * b)) k := congrFun hΩ k
  have inj : Function.Injective (algebraMap (NormalClosureIntegers K) ℂ_[p]) := fun x y k => by
    have z : ‖Subtype.val (x - y : NormalClosureIntegers K)‖ = 0 := (WeightCharacter.norm_alg (K := K) (x - y)).symm.trans (by rw [map_sub, k, sub_self, norm_zero])
    exact sub_eq_zero.1 (Subtype.ext (norm_eq_zero.1 z))
  refine ⟨fun k n => inj (by rw [eq, map_zero, Set.indicator_of_notMem fun m => n (le m)]), fun e k u hu v hv => ?_⟩
  rw [Overconvergence.dvd_iff, map_sub, eq, eq]
  have stab {k : GL (Fin N) K × GL (Fin N) K} {u v} (hk : k ∈ 𝔉.U j) (hu : u ∈ lev K N (h₁ + h₂)) (hv : v ∈ lev K N (h₁ + h₂)) : (k.1 * u, k.2 * v) ∈ 𝔉.U j := by
    have hk' : (k.1, k.2⁻¹) ∈ U := (hU _).2 (by simpa using hk)
    have hv' : k.2 * v * k.2⁻¹ ∈ lev K N (h₁ + h₂) := conj_lev (le hk).2 hv
    have : (u, (k.2 * v * k.2⁻¹)⁻¹) ∈ U := (hU _).2 (by
      rw [inv_inv]
      exact hh ⟨basis_lev.antitone (Nat.le_add_right _ _) hu, basis_lev.antitone (Nat.le_add_left _ _) hv'⟩)
    have := (hU _).1 (U.mul_mem hk' this)
    simpa [mul_assoc] using this
  have hl : lev K N (h₁ + h₂ + e) ≤ lev K N (h₁ + h₂) := basis_lev.antitone (Nat.le_add_right _ e)
  have iff : (k.1 * u, k.2 * v) ∈ 𝔉.U j ↔ k ∈ 𝔉.U j :=
    ⟨fun m => by simpa using stab m (inv_mem (hl hu)) (inv_mem (hl hv)), fun m => stab m (hl hu) (hl hv)⟩
  simp only [Set.indicator_apply, iff]
  split_ifs with w
  swap; · simp
  show ‖monom m D (a * (k.1 * u * (k.2 * v)) * b) - monom m D (a * (k.1 * k.2) * b)‖ ≤ _
  rw [show a * (k.1 * u * (k.2 * v)) * b = a * (k.1 * k.2) * b * ((k.2 * b)⁻¹ * u * (k.2 * b)⁻¹⁻¹ * (b⁻¹ * v * b⁻¹⁻¹)) by group]
  exact (Overconvergence.monom_cong ((compactSubgroupGL K N).mul_mem ((compactSubgroupGL K N).mul_mem ha ((compactSubgroupGL K N).mul_mem (le w).1 (le w).2)) hb)
    (mul_mem (conj_lev (inv_mem ((compactSubgroupGL K N).mul_mem (le w).2 hb)) hu) (conj_lev (inv_mem (show b ∈ compactSubgroupGL K N from hb)) hv)) m D).2.trans (qle (by omega))

end ArtinAllFieldsProofs.AnalyticPairing.ShiftOverAux
