import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.SpreadingOut.Annihilators
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.SpreadingOut.BoundaryValues
noncomputable section
namespace ArtinSoluble.C.Spread
open P PadicHodge Filter

variable {p : ℕ} [hp : Fact p.Prime] {𝕂 σ R : Type} [NormedField 𝕂] [NormedAlgebra (Qp p) 𝕂] [Fintype σ] [CommRing R] {f : ℕ}
  {ℓ : σ → ℚ_[p]} {y : Chars p σ → R →+* Qp p}

variable (f ℓ y) in
structure Slot where
  odd : p ≠ 2
  iw : ∀ c, IsIwasawa (y · c)
  H : Subgroup (Γ p)
  ext : IsExt f H
  μ : Γ p → (Qp p)ˣ
  isChar : P.IsChar H μ
  π : Γ p → σ → ℤ_[p]
  isHom : P.IsHom H π
  log : ∃ a : ℚ_[p], ‖a‖ = 1 ∧ ∀ g ∈ H, ∑ i, ℓ i * π g i = a * logEps g
  typ : Set (Γ p)
  ne : typ.Nonempty
  same : ∀ s t τ, P.Over f s τ → P.Over f t τ → s ∈ typ → t ∈ typ
  m : ℕ
  x : Fin m → H
  r : Fin m → R
  u : Γ p → Fin m → R
  u_x : ∀ k, u (x k) = Pi.single k 1
  univ : ∀ g : H, ∃ c, ∀ ξ, y ξ c = (μ * along π ξ) g - 1
  two : ∀ g ∈ H, ∃ a, ∀ ξ, y ξ (a ⬝ᵥ r) = (μ * along π ξ) g - epsL g
  iff : ∀ ξ h, h ∈ P.Z1 H (P.ofChar (μ * along π ξ)) ↔ (y ξ ∘ r) ⬝ᵥ (fun k => h (x k)) = 0 ∧ ∀ g ∈ H, h g = (y ξ ∘ u g) ⬝ᵥ fun k => h (x k)

namespace Slot
variable [NeZero f] (S : Slot f ℓ y) (z : Roots p) {ξ ψ : Chars p σ} {h : Γ p → Qp p} {k : Bool} {s : Γ p} {X : Set (Chars p σ)}

abbrev ch (ξ : Chars p σ) := S.μ * along S.π ξ
abbrev Z (ξ : Chars p σ) := P.Z1 S.H (P.ofChar (S.ch ξ))
open Classical in
def J : Finset (ZMod f) := {τ | ∀ s, P.Over f s τ → s ∉ S.typ}
def U (k : Bool) (ξ : Chars p σ) := Submodule.span (Qp p) (bk S.H (S.ch ξ) (S.J : Set (ZMod f)) k)
def vals (k : Bool) (ξ : Chars p σ) : Set (Fin S.m → Qp p) := (fun (h : Γ p → Qp p) i => h (S.x i).1) '' S.U k ξ

def BranchWeightCondition (k : Bool) (ξ : Chars p σ) : Prop := ∀ s, (k → s ∉ S.typ → ∃ j : ℕ, P.wt (S.ch ξ) s = -j) ∧
  (¬ k → s ∈ S.typ → ∃ j : ℕ, P.wt (S.ch ξ) s = j + 1)

def Reg (k : Bool) (ξ : Chars p σ) : Prop := ¬ Set.EqOn (S.ch ξ) epsL S.H ∧
  (k → ¬ Exceptional S.H (epsL / S.ch ξ) (Subtype.val : ↥S.typᶜ → _)) ∧ (¬ k → ¬ Exceptional S.H (S.ch ξ) (Subtype.val : S.typ → _))

theorem isChar_ch (ξ) : P.IsChar S.H (S.ch ξ) := isChar_along S.isChar S.isHom ξ

theorem mem_J {τ} (o : P.Over f s τ) : τ ∈ S.J ↔ s ∉ S.typ := by
  simp only [J, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨(· s o), fun n t a b => n (S.same t s τ a o b)⟩

theorem not_J {τ} (o : P.Over f s τ) : τ ∉ S.J ↔ s ∈ S.typ := (S.mem_J o).not_left

variable (f s) in
theorem exists_over : ∃ τ, P.Over f s τ := (exists_overHom p f).elim fun d h => ⟨d s, (h.2 _ _).2 rfl⟩

theorem allows (w : S.BranchWeightCondition k ξ) : Allows (S.ch ξ) (S.J : Set (ZMod f)) k := by
  cases k
  exacts [fun τ h s o => (w s).2 nofun ((S.not_J o).1 h), fun τ h s o => (w s).1 rfl ((S.mem_J o).1 h)]

theorem branchWeightCondition_mul (w : S.BranchWeightCondition k ξ) (o : IsOfFinOrder ψ) : S.BranchWeightCondition k (ψ * ξ) := by
  rwa [BranchWeightCondition, ch, along_mul, wt_finite S.ext.1 (S.isChar_ch ξ) S.isHom o]

theorem B_le_Z : P.B1 S.H (P.ofChar (S.ch ξ)) ≤ S.Z ξ := fun h ⟨u, (e : ∀ g ∈ S.H, h g = S.ch ξ g * u - u)⟩ =>
  ⟨fun a ha b hb => show _ = _ + S.ch ξ a * h b by rw [e _ (mul_mem ha hb), e a ha, e b hb, (S.isChar_ch ξ).1 a ha b hb, Units.val_mul]; ring,
    fun φ => (IsModuleTopology.continuous_of_linearMap φ).comp_continuousOn
      ((((S.isChar_ch ξ).2.mul continuousOn_const).sub continuousOn_const).congr e)⟩

theorem mem_true (w : S.BranchWeightCondition true ξ) : h ∈ S.U true ξ ↔ h ∈ S.Z ξ ∧ ∀ s ∉ S.typ, expStar z (S.ch ξ) s h = 0 := by
  have K {h} (a : h ∈ S.Z ξ) {τ} (b : τ ∈ S.J) := kerExpStar_iff z S.odd S.ext.1 (S.isChar_ch ξ) (NeZero.pos f) S.ext (S.allows w τ b) a
  refine ⟨fun m => ?_, fun a => Submodule.subset_span ⟨a.1, fun τ b => (K a.1 b).2 fun s o => a.2 s ((S.mem_J o).1 b)⟩⟩
  have hZ : h ∈ S.Z ξ := Submodule.span_le.2 (fun _ a => a.1) m
  refine ⟨hZ, fun s n => ?_⟩
  obtain ⟨τ, o⟩ := exists_over f s
  have b := (S.mem_J o).2 n
  obtain ⟨L, Ω, Ω0, -, hL⟩ := expStar_linear z S.odd S.ext.1 (S.isChar_ch ξ) ((w s).1 rfl n).choose_spec
  have : L h = 0 := (Submodule.span_le (p := LinearMap.ker L)).2 (fun c a => (map_eq_zero (algebraMap (Qp p) ℂ_[p])).1
    ((div_eq_zero_iff.1 ((hL c a.1).symm.trans ((K a.1 b).1 (a.2 τ b) s o))).resolve_right Ω0)) m
  simp [hL h hZ, this]

theorem U_false (w : S.BranchWeightCondition false ξ) : S.U false ξ = .span _ {h | ∃ Ω, ∃ s ∈ S.typ, IsExpAt z S.H (S.ch ξ) s h Ω} := by
  have K {h τ} (b : τ ∉ S.J) := imExp_iff (h := h) z S.odd S.ext.1 (S.isChar_ch ξ) (NeZero.pos f) S.ext (S.allows w τ b)
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono fun h ⟨Ω, s, t, e⟩ => ?_)
  · rintro h (⟨b, -⟩ | ⟨-, τ, b, e⟩)
    · obtain ⟨s, t⟩ := S.ne
      obtain ⟨c, Ω, e⟩ := exists_isExpAt z S.odd S.ext.1 (S.isChar_ch ξ) ((w s).2 nofun t).choose_spec
      refine (Submodule.add_mem_iff_left (y := c) _ (Submodule.subset_span ?_)).1 (Submodule.subset_span ?_)
      exacts [⟨Ω, s, t, e⟩, ⟨Ω, s, t, (e.iff z S.odd S.ext.1 (S.isChar_ch ξ)).2 ⟨1, one_ne_zero, (one_mul Ω).symm, by simpa using b⟩⟩]
    · exact Submodule.span_mono (by exact fun c ⟨s, Ω, o, e⟩ => ⟨Ω, s, (S.not_J o).1 b, e⟩) ((K b).1 e)
  obtain ⟨τ, o⟩ := exists_over f s
  exact .inr ⟨e.mem z S.odd S.ext.1 (S.isChar_ch ξ), τ, (S.not_J o).2 t, (K ((S.not_J o).2 t)).2 (Submodule.subset_span ⟨s, Ω, o, e⟩)⟩

theorem U_le : S.U k ξ ≤ S.Z ξ := Submodule.span_le.2 (by cases k; exacts [fun _ a => a.elim (·.2) (·.1), fun _ a => a.1])

theorem B_le (w : S.BranchWeightCondition k ξ) : P.B1 S.H (P.ofChar (S.ch ξ)) ≤ S.U k ξ := fun h b => by
  obtain ⟨z⟩ := Roots.nonempty (p := p)
  cases k
  · exact Submodule.subset_span (.inl ⟨b, S.B_le_Z b⟩)
  refine (S.mem_true z w).2 ⟨S.B_le_Z b, fun s n => ?_⟩
  obtain ⟨L, Ω, -, L0, hL⟩ := expStar_linear z S.odd S.ext.1 (S.isChar_ch ξ) ((w s).1 rfl n).choose_spec
  simp [hL h (S.B_le_Z b), L0 h b]

def fam (a : Fin S.m → R) (i : Fin S.m) (ξ : Chars p σ) (g : Γ p) : Qp p := y ξ (S.u g ⬝ᵥ (Pi.single i (a ⬝ᵥ S.r) - S.r i • a))

theorem isFamily (a i) : IsFamily S.H S.π (P.ofChar S.μ) (S.fam a i) := by
  refine ⟨fun ξ => ?_, fun g _ φ => ?_⟩
  · rw [show P.twist (P.ofChar S.μ) (along S.π ξ) = P.ofChar (S.μ * along S.π ξ) from
      funext fun g => by simp [P.twist, P.ofChar, smul_smul, mul_comm], S.iff]
    simp only [fam, S.u_x, single_one_dotProduct]
    exact ⟨((y ξ).map_dotProduct _ _).symm.trans (by simp [dotProduct_comm]), fun g _ => (y ξ).map_dotProduct _ _⟩
  obtain ⟨b, E, _, m, ⟨M, hM⟩, e⟩ : IsIwasawa (S.fam a i · g) := S.iw _
  have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) (φ 1))
  exact ⟨φ 1 • b, .adjoin _ {φ 1} ⊔ E, inferInstance, fun n => mul_mem (SetLike.le_def.1 le_sup_left (IntermediateField.mem_adjoin_simple_self _ _))
    (SetLike.le_def.1 le_sup_right (m n)), ⟨_, fun n => norm_mul_le_of_le le_rfl (hM n)⟩,
    funext fun ξ => by rw [Disc.ev_smul, ← e, mul_comm, ← smul_eq_mul, ← φ.map_smul]; simp⟩

theorem sum_fam (a) (hh : h ∈ S.Z ξ) {L : Module.Dual (Qp p) _} (hL : ∀ h ∈ P.B1 S.H (P.ofChar (S.ch ξ)), L h = 0) :
    (fun i => L (S.fam a i ξ)) ⬝ᵥ (fun i => h (S.x i)) = y ξ (a ⬝ᵥ S.r) * L h := by
  obtain ⟨e1, e2⟩ := (S.iff ξ h).1 hh
  have := hL (∑ i, h (S.x i) • S.fam a i ξ - y ξ (a ⬝ᵥ S.r) • h) ⟨0, fun g hg => by
    have : ∑ i, h (S.x i) * S.fam a i ξ g = (y ξ (a ⬝ᵥ S.r) • (y ξ ∘ S.u g) - y ξ (S.u g ⬝ᵥ a) • (y ξ ∘ S.r)) ⬝ᵥ fun i => h (S.x i) :=
      Finset.sum_congr rfl fun i _ => by simp [fam]; ring
    simp [this, e1, ← e2 g hg]⟩
  rw [dotProduct_comm, dotProduct]; simpa [sub_eq_zero] using this

theorem r_mem : algebraMap _ 𝕂 ∘ y ξ ∘ S.r ∈ ann 𝕂 (S.vals k ξ) :=
  rat_mem_ann (Set.forall_mem_image.2 fun h m => ((S.iff ξ h).1 (S.U_le m)).1)

theorem ann_eq (w : S.BranchWeightCondition k ξ) {a} (d : y ξ (a ⬝ᵥ S.r) ≠ 0) :
    ann 𝕂 (S.vals k ξ) = (𝕂 ∙ algebraMap _ 𝕂 ∘ y ξ ∘ S.r) ⊔ forms 𝕂 (bk S.H (S.ch ξ) (S.J : Set (ZMod f)) k) (S.fam a · ξ) := by
  refine le_antisymm (ann_le fun v hv => ?_) (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 S.r_mem) (Submodule.span_le.2 ?_))
  · refine (Submodule.smul_mem_iff _ ((map_ne_zero (algebraMap _ 𝕂)).2 d)).1 (Submodule.mem_sup.2
      ⟨_, Submodule.smul_mem _ (algebraMap _ 𝕂 (v ⬝ᵥ y ξ ∘ a)) (Submodule.mem_span_singleton_self _), _, Submodule.subset_span
        ⟨dotProductBilin (Qp p) (Qp p) v ∘ₗ LinearMap.funLeft (Qp p) (Qp p) fun i => (S.x i).1, fun h m => hv _ ⟨h, Submodule.subset_span m, rfl⟩, rfl⟩, funext fun i => ?_⟩)
    have : (fun j => S.fam a i ξ (S.x j)) = Pi.single i (y ξ (a ⬝ᵥ S.r)) - y ξ (S.r i) • (y ξ ∘ a) := by
      ext; simp [fam, S.u_x, Pi.single_apply, apply_ite (y ξ), eq_comm]
    change _ * _ + algebraMap _ 𝕂 (v ⬝ᵥ fun j => S.fam a i ξ (S.x j)) = _ * _
    simp [this]; ring
  rintro _ ⟨L, hL, rfl⟩
  replace hL : ∀ h ∈ S.U k ξ, L h = 0 := (Submodule.span_le (p := LinearMap.ker L)).2 hL
  exact rat_mem_ann (Set.forall_mem_image.2 fun h m => by rw [S.sum_fam a (S.U_le m) fun h b => hL h (S.B_le w b), hL h m, mul_zero])

theorem eventually_ne : ∃ g ∈ S.H, ∀ ξ, ∀ᶠ n in atTop, S.ch (z.θ ℓ n * ξ) g ≠ epsL g := by
  obtain ⟨a, a1, hℓ⟩ := S.log
  obtain ⟨g, hg, g0⟩ : ∃ g ∈ S.H, logEps g ≠ 0 := by
    by_contra! e
    exact one_ne_zero ((HasWt.eps (s := (1 : Γ p))).unique (HasWt.zero.congr
      (eventually_of_mem (S.ext.1.mem_nhds S.H.one_mem) fun g hg => by rw [← PadicPeriodWeights.logEps_eq, e g hg, map_zero])))
  refine ⟨g, hg, fun ξ => by_contra fun fr => ?_⟩
  simp only [ch, along_mul] at fr
  obtain ⟨m, hm⟩ := Frequently.exists fr
  have big : Tendsto (fun n : ℕ => ‖a * logEps g / (p : ℚ_[p]) ^ n‖) atTop atTop := by
    simpa [a1] using (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 hp.out.one_lt)).const_mul_atTop (norm_pos_iff.2 g0)
  refine fr ((big.eventually_gt_atTop (1 + ‖a * logEps g / (p : ℚ_[p]) ^ m‖)).mono fun n lt hn => lt.not_ge ?_)
  refine sub_le_iff_le_add.1 ((norm_sub_norm_le ..).trans ((z.ker _).1 ?_))
  rw [ofAdd_sub, map_div, div_eq_one, ← hℓ g hg]; exact mul_left_cancel (hn.trans hm.symm)

theorem eventually_reg : ∀ᶠ n in atTop, S.Reg k (z.θ ℓ n * ξ) := by
  obtain ⟨a, a1, hℓ⟩ := S.log
  have a0 : a ≠ 0 := by rintro rfl; simp at a1
  obtain ⟨g, hg, ne⟩ := S.eventually_ne z
  filter_upwards [ne ξ, eventually_not_period z S.odd S.ext.1 (S.isChar_ch ξ) S.isHom a0 hℓ,
    eventually_not_period (π := -S.π) (ℓ := ℓ) z S.odd S.ext.1 (isChar_dagger (S.isChar_ch ξ))
      ⟨fun x hx y hy => by simp [S.isHom.1 x hx y hy, add_comm], S.isHom.2.neg⟩ (neg_ne_zero.2 a0) (by simpa using hℓ)] with n e e1 e2
  refine ⟨fun k => e (k hg), fun _ => mt And.left ?_, fun _ => mt And.left (by rwa [ch, along_mul])⟩
  rwa [ch, along_mul, ← div_div, div_eq_mul_inv _ (along _ _), show (along S.π (z.θ ℓ n))⁻¹ = along (-S.π) (z.θ ℓ n) from
    funext fun g => by simp [along]]

theorem exists_hasBoundaryValue_ann (P101 : PadicPeriodTheoremForCharacter p) (h7 : 7 ≤ p) (B : Boundary p 𝕂) (tw : ∀ c, ∃ a, B.IsTw ℓ (fun ξ => algebraMap _ 𝕂 (y ξ c)) a) :
    ∃ (r : Type) (_ : Fintype r) (𝔟 : r → _), ∀ k ξ, S.BranchWeightCondition k ξ → HasBoundaryValue B ℓ (ofType f 0 0) (fun ξ => ann 𝕂 (S.vals k ξ)) 𝔟 ξ := by
  obtain ⟨_, a1, hℓ⟩ := S.log
  obtain ⟨r, hr, -⟩ := S.ext.exists_embeddings_over
  obtain ⟨g, hg, ne⟩ := S.eventually_ne B.toRoots
  obtain ⟨a, ha⟩ := S.two g hg
  obtain ⟨𝔟, H⟩ := Spread.exists_boundaryValue_universal_pow P101 h7 (NeZero.pos f) B S.ext hr S.isChar S.isHom a1 hℓ le_rfl S.J
  choose t ht using tw
  refine ⟨_, inferInstance, Option.elim' (t ∘ S.r) fun i j => 𝔟 i (S.fam a j), fun k ξ w => ?_⟩
  obtain ⟨bd, m, e1, e2⟩ := H _ _ (S.isFamily a) k ξ (S.allows w)
  refine ⟨Option.rec (fun _ => (ht _).1) bd, Option.elim' (fun j => ⟨(_, _), (ht (S.r j)).2 ξ⟩) m, ?_⟩
  simp only [rows, Option.range_eq, Submodule.span_insert]
  refine ⟨congrArg _ e1, ?_⟩
  filter_upwards [e2, (ne ξ).filter_mono (inf_le_left : ofType f 0 0 ≤ _)] with n e d
  exact (S.ann_eq (a := a) (S.branchWeightCondition_mul w (B.isOfFinOrder_θ ..)) (by rwa [ha, sub_ne_zero, Ne, Units.val_inj])).trans (congrArg _ e)

variable [CompleteSpace 𝕂] (e : ℂ_[p] →ₐ[Qp p] 𝕂) (he : ∀ x, ‖e x‖ = ‖x‖) (hψ : ψ ∈ X)
include z he hψ

theorem sect_true (w : S.BranchWeightCondition true ψ) (reg : S.Reg true ψ) (hX : ∀ ξ ∈ X, ∀ s ∉ S.typ, P.wt (S.ch ξ) s = P.wt (S.ch ψ) s) :
    ann 𝕂 (S.vals true ψ) ≤ sect X (fun ξ => ann 𝕂 (S.vals true ξ)) ψ := ann_le fun t ht => by_contra fun n => by
  have ec (x : Qp p) : e x = algebraMap _ 𝕂 x := e.commutes x
  obtain ⟨φ, ne, hφ⟩ := Submodule.exists_le_ker_of_notMem (v := t)
    (p := ((sect X (fun ξ => ann 𝕂 (S.vals true ξ)) ψ).restrictScalars (Qp p)).comap ((Algebra.linearMap (Qp p) 𝕂).compLeft (Fin S.m))) n
  obtain ⟨v, rfl⟩ := (dotProductEquiv (Qp p) _).surjective φ
  have o (t) (m : algebraMap _ 𝕂 ∘ t ∈ sect X (fun ξ => ann 𝕂 (S.vals true ξ)) ψ) : t ⬝ᵥ v = 0 := (dotProduct_comm ..).trans (hφ m)
  obtain ⟨h, hZ, rfl⟩ : ∃ h ∈ S.Z ψ, (fun i => h (S.x i)) = v := by
    have : (fun i => (y ψ ∘ S.u (S.x i)) ⬝ᵥ v) = v := by simp [S.u_x, dotProduct, Pi.single_apply]
    refine ⟨fun g => (y ψ ∘ S.u g) ⬝ᵥ v, (S.iff _ _).2 ?_, this⟩
    rw [this]; exact ⟨o _ ⟨fun i => ⟨_, mem_hol_of_isIwasawa (S.iw (S.r i))⟩, fun _ _ => S.r_mem, rfl⟩, fun _ _ => rfl⟩
  refine ne ((dotProduct_comm ..).trans (ht _ ⟨h, (S.mem_true z w).2 ⟨hZ, fun s hs => ?_⟩, rfl⟩))
  obtain ⟨g, hg, d⟩ := not_forall₂.1 reg.1
  obtain ⟨a, ha⟩ := S.two g hg
  obtain ⟨j, hj⟩ := (w s).1 rfl hs
  have wt (ξ) (x : ξ ∈ X) := (hX ξ x s hs).trans hj
  choose! L Ω Ω0 L0 hL using fun ξ x => expStar_linear z S.odd S.ext.1 (S.isChar_ch ξ) (wt ξ x)
  have k (ξ) (x : ξ ∈ X) : (fun i => e (expStar z (S.ch ξ) s (S.fam a i ξ))) = (e (Ω ξ))⁻¹ • algebraMap _ 𝕂 ∘ fun i => L ξ (S.fam a i ξ) :=
    funext fun i => by
      rw [hL ξ x _ (by convert (S.isFamily a i).1 ξ using 2; funext g; simp [P.twist, P.ofChar, smul_smul, mul_comm]), map_div₀, ec]
      exact div_eq_inv_mul ..
  have := o _ ((Submodule.smul_mem_iff _ (inv_ne_zero ((map_ne_zero e).2 (Ω0 ψ hψ)))).1
    ⟨fun i => ⟨_, map_mem_hol e he (holOn_expStar z S.odd S.ext.1 S.isChar S.isHom (S.isFamily a i)) wt⟩, fun ξ x => by
      refine (congrArg (· ∈ _) (k ξ x)).mpr (Submodule.smul_mem _ _ (rat_mem_ann (Set.forall_mem_image.2 fun c m => ?_)))
      obtain ⟨c1, c2⟩ := (S.mem_true z fun s => ⟨fun _ n => hX ξ x s n ▸ (w s).1 rfl n, by simp⟩).1 m
      rw [S.sum_fam a c1 (L0 ξ x), (map_eq_zero (a := L ξ c) (algebraMap (Qp p) ℂ_[p])).1
        ((div_eq_zero_iff.1 ((hL ξ x c c1).symm.trans (c2 s hs))).resolve_right (Ω0 ξ x)), mul_zero], k ψ hψ⟩)
  rw [S.sum_fam a hZ (L0 ψ hψ), mul_eq_zero, ha, sub_eq_zero, Units.val_inj] at this
  simp [hL ψ hψ h hZ, this.resolve_left d]

theorem sect_false (w : S.BranchWeightCondition false ψ) (reg : S.Reg false ψ) (hX : ∀ ξ ∈ X, ∀ s ∈ S.typ, P.wt (S.ch ξ) s = P.wt (S.ch ψ) s) :
    ann 𝕂 (S.vals false ψ) ≤ sect X (fun ξ => ann 𝕂 (S.vals false ξ)) ψ := fun t ht => by
  have ec (x : Qp p) : e x = algebraMap _ 𝕂 x := e.commutes x
  obtain ⟨I, _, s, s1, s2, s3⟩ : ∃ (I : Type) (_ : Fintype I) (s : I → Γ p), (∀ i, s i ∈ S.typ) ∧ (∀ i j, (s i)⁻¹ * s j ∈ S.H → i = j) ∧
      ∀ t ∈ S.typ, ∃ i, (s i)⁻¹ * t ∈ S.H := by
    have := S.H.quotient_finite_of_isOpen S.ext.1
    choose s a b using fun i : (QuotientGroup.mk '' S.typ : Set (Γ p ⧸ S.H)) => i.2
    refine ⟨_, .ofFinite _, s, a, ?_⟩
    simp only [← QuotientGroup.eq, b]; exact ⟨fun _ _ => Subtype.ext, fun t h => ⟨⟨_, t, h, rfl⟩, rfl⟩⟩
  choose j hj using fun i => (w _).2 nofun (s1 i)
  have wt (i ξ) (x : ξ ∈ X) := (hX ξ x _ (s1 i)).trans (hj i)
  choose! c Ω hc using fun i ξ x => exists_isExpAt z S.odd S.ext.1 (S.isChar_ch ξ) (wt i ξ x)
  obtain ⟨b, hb⟩ : ∃ b : Chars p σ → Γ p → Qp p, ∀ ξ g, b ξ g = S.ch ξ g - 1 := ⟨_, fun _ _ => rfl⟩
  have bB (ξ) : b ξ ∈ P.B1 S.H (P.ofChar (S.ch ξ)) := ⟨1, fun g _ => (hb ξ g).trans (congrArg (· - 1) (mul_one _).symm)⟩
  choose γ hγ using S.univ
  replace hγ (g ξ) := (hγ g ξ).trans (hb ξ g).symm
  obtain ⟨g, g0⟩ : ∃ g : S.H, b ψ g ≠ 0 := by
    by_contra! k
    obtain ⟨i, -⟩ := s3 _ S.ne.some_mem
    refine Nat.cast_add_one_ne_zero _ ((hj i).symm.trans (wt_of_finOrder S.ext.1 fun g hg => ?_))
    rw [Units.val_eq_one.1 (sub_eq_zero.1 ((hb ψ g).symm.trans (k ⟨g, hg⟩)))]; exact .one
  let v (ξ) : Option I → Γ p → Qp p := Option.elim' (b ξ) fun i => b ξ g • c i ξ - c i ξ g • b ξ
  have vU : ∀ i, v ψ i ∈ S.U false ψ := Option.rec (S.B_le w (bB ψ)) fun i => sub_mem
    (Submodule.smul_mem _ _ ((S.U_false z w).ge (Submodule.subset_span ⟨_, _, s1 i, hc i ψ hψ⟩))) (Submodule.smul_mem _ _ (S.B_le w (bB ψ)))
  have ind : LinearIndependent (Qp p) fun i k => v ψ i (S.x k) := Fintype.linearIndependent_iff.2 fun a ha => by
    have k (x) (hx : x ∈ S.H) : ∑ i, a i * v ψ i x = 0 := by
      simp only [funext_iff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at ha
      simpa [-Fintype.sum_option, ha] using ((S.iff ψ (∑ i, a i • v ψ i)).1 (S.U_le (sum_mem fun i _ => Submodule.smul_mem _ _ (vU i)))).2 x hx
    have a0 : a none = 0 := by simpa [v, mul_comm, g0] using k g g.2
    have := exp_independent z S.odd S.ext.1 (S.isChar_ch ψ) s2 (fun x => reg.2.2 nofun ⟨x.1, fun t n => x.2 t fun i => n ⟨_, s1 i⟩⟩) (hc · ψ hψ)
      (a := fun i => a i * b ψ g) ⟨∑ i : I, a i * c i ψ g, fun x hx => show _ = S.ch ψ x * (∑ i : I, a i * c i ψ g) - _ by
        have := k x hx
        simp [v, a0, mul_sub, ← mul_assoc, ← Finset.sum_mul] at this
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [hb ψ x] at this; linear_combination this⟩
    exact Option.rec a0 fun i => (mul_eq_zero_iff_right g0).1 (congrFun this i)
  obtain ⟨Y, Y1, rfl⟩ := ann_le_sect (w := fun ξ i k => v ξ i (S.x k)) hψ ind (by
    rintro (_ | i)
    · exact ⟨fun k => ⟨_, mem_hol_of_isIwasawa (S.iw (γ (S.x k)))⟩, fun ξ _ => ⟨1, by simp [v, hγ]⟩⟩
    choose Y Y1 Y2 using fun k => holOn_exp (s := s i) (j := j i) z S.odd S.ext.1 S.isChar S.isHom ![S.x k, g]
      (fun n => S.iw (![γ g, -γ (S.x k)] n)) (fun _ => by simp [hγ, hb]; ring)
    refine ⟨fun k => ⟨_, map_mem_hol e he (Y1 k) (wt i)⟩, fun ξ x => ⟨(e (Ω i ξ))⁻¹, ?_, fun k => ?_⟩⟩
    · obtain ⟨_, _, _, _, -, -, -, -, n, -⟩ := hc i ξ x
      simpa using n
    · change e (Y k ξ) = _
      rw [Y2 k ξ _ _ (hc i ξ x), map_div₀, ec]; simp [v, hγ]; ring) .univ (Set.forall_mem_image.2 fun i _ => ht _ ⟨_, vU i, rfl⟩)
  refine (Submodule.smul_mem_iff _ ((map_ne_zero (algebraMap _ 𝕂)).2 ((hγ g ψ).trans_ne g0))).1
    ⟨fun k => ⟨_, mem_hol_of_isIwasawa (S.iw (γ g))⟩ * Y k, fun ξ x => ?_, rfl⟩
  change algebraMap _ 𝕂 (y ξ (γ g)) • (fun k => (Y k).1 ξ) ∈ _
  by_cases n : b ξ g = 0
  · simp [hγ, n]
  let N := LinearMap.ker (dotProductBilin (Qp p) (Qp p) (fun k => (Y k).1 ξ) ∘ₗ (Algebra.linearMap _ 𝕂).compLeft _ ∘ₗ
    LinearMap.funLeft (Qp p) (Qp p) fun k => (S.x k).1)
  have vN (i) : v ξ i ∈ N := Y1 ξ x _ ⟨i, Finset.mem_univ _, rfl⟩
  refine Submodule.smul_mem _ _ (Set.forall_mem_image.2 (?_ : S.U false ξ ≤ N))
  rw [S.U_false z fun s => ⟨nofun, fun _ n => hX ξ x s n ▸ (w s).2 nofun n⟩, Submodule.span_le]
  rintro h ⟨Ω', t, tt, ex⟩
  obtain ⟨i, hi⟩ := s3 t tt
  obtain ⟨a, -, -, u, hu⟩ := (((hc i ξ x).mul z S.odd S.ext.1 (S.isChar_ch ξ) hi).iff z S.odd S.ext.1 (S.isChar_ch ξ) (c' := h) (Ω' := Ω')).1
    (by rwa [mul_inv_cancel_left])
  have cN : c i ξ ∈ N := (N.smul_mem_iff n).1 ((N.sub_mem_iff_left (N.smul_mem _ (vN none))).1 (vN (some i)))
  have con {h h' : Γ p → Qp p} (m : h ∈ N) (k : ∀ g ∈ S.H, h' g = h g) : h' ∈ N := by
    change (fun k => (Y k).1 ξ) ⬝ᵥ (fun i => algebraMap _ 𝕂 (h' (S.x i))) = 0
    simp only [fun i => k _ (S.x i).2]; exact m
  exact (N.sub_mem_iff_left (N.smul_mem a (N.smul_mem _ cN))).1 (con (N.smul_mem u (vN none)) fun g hg =>
    (hu g hg).trans (show S.ch ξ g * u - u = u * b ξ g by rw [hb]; ring))

end Slot
end ArtinSoluble.C.Spread
