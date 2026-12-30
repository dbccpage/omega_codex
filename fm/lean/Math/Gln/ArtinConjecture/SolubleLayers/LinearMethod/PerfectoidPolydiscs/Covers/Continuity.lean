import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Covers.Polydisc
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Covers.Group
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Radical.Main
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]
variable {F : Model 𝔈 K} {Λ : Legs F} {N : ℕ} {J T : Type} [Fintype J] [TopologicalSpace T]

section
variable {R S : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S] {Z Z' : Set (Pt p S)}
def IsContFam (ρ : T → R →ₐ[ℂ_[p]] S) (Z : Set (Pt p S)) : Prop :=
  ∀ t₀, ∀ V ⊆ Z, IsCompact V → ∀ s, ∀ ε > 0, ∀ᶠ t in 𝓝 t₀, ∀ x ∈ V, x (ρ t s - ρ t₀ s) < ε

theorem IsContFam.continuousOn {ρ : T → R →ₐ[ℂ_[p]] S} (h : IsContFam ρ Z) (hZ : IsSpace Z) :
    ContinuousOn (fun a : T × Pt p S => a.2.comap (ρ a.1)) (.univ ×ˢ Z) := by
  refine Pt.isEmbedding.continuousOn_iff.2 (continuousOn_pi.2 fun s ⟨t, x⟩ hx => ?_)
  obtain ⟨V, hV, c, m⟩ := hZ x hx.2
  refine Tendsto.congr_dist ((Pt.continuous_val (ρ t s)).snd'.continuousWithinAt (x := (t, x))) (Metric.tendsto_nhds.2 fun ε hε => ?_)
  rw [nhdsWithin_prod_eq, nhdsWithin_univ]
  filter_upwards [(h t V hV c s ε hε).prod_mk m] with a ha
  rw [Real.dist_0_eq_abs, abs_dist, dist_comm]
  exact (abs_sub_map_le_sub a.2 _ _).trans_lt (ha.1 _ ha.2)
theorem IsContFam.isAction [Group T] {ρ : T →* S →ₐ[ℂ_[p]] S} (h : IsContFam ρ Z) (le : Z' ⊆ Z) (st : ∀ γ, Set.MapsTo (Pt.comap (ρ γ)) Z' Z') :
    IsAction ρ Z' := ⟨st, fun V hV => by simpa only [map_one, AlgHom.one_apply] using h 1 V (hV.trans le)⟩
end

namespace PerfectoidCovers
open Disc
variable {ι κ μ X Y Z S : Type} [Fintype ι] [Fintype κ] [Fintype μ] {D : Disc p ι X} {E : Disc p κ Y} {G : Disc p μ Z} {l : Filter S} {x y : S → X} {ρ : ℝ}

variable (D l x y) in
def Close : Prop := ∀ i, (∀ᶠ ρ in 𝓝[<] 1, ∀ᶠ s in l, ‖D.T (x s) i 1‖ ≤ ρ ∧ ‖D.T (y s) i 1‖ ≤ ρ) ∧
  ∀ a, Tendsto (fun s => D.T (x s) i a - D.T (y s) i a) l (𝓝 0)

theorem Close.intro (hρ : ρ < 1) (hx : ∀ᶠ s in l, D.rad (x s) ≤ ρ) (hy : ∀ᶠ s in l, D.rad (y s) ≤ ρ)
    (h : ∀ i a, Tendsto (fun s => D.T (x s) i a - D.T (y s) i a) l (𝓝 0)) : Close D l x y := fun i => ⟨by
  filter_upwards [Ico_mem_nhdsLT hρ] with r hr
  filter_upwards [hx, hy] with s a b using ⟨(Ser.norm_T_le _ i).trans (a.trans hr.1), (Ser.norm_T_le _ i).trans (b.trans hr.1)⟩, h i⟩
theorem Close.bdd (h : Close D l x y) : ∃ ρ < 1, (∀ᶠ s in l, D.rad (x s) ≤ ρ) ∧ ∀ᶠ s in l, D.rad (y s) ≤ ρ := by
  obtain ⟨ρ, hρ, H⟩ := exists_rad (eventually_all.2 fun i => (h i).1)
  exact ⟨ρ, hρ.2, by simpa only [rad, pi_norm_le_iff_of_nonneg hρ.1.le, eventually_all, eventually_and, forall_and] using H⟩
theorem Close.tendsto (h : Close D l x y) {f} (hf : f ∈ D.hol) : Tendsto (fun s => f (x s) - f (y s)) l (𝓝 0) :=
  have ⟨_, hρ, a, b⟩ := h.bdd
  LocalModelAction.tendsto_sub hf hρ a b fun i => (h i).2
theorem Close.map (h : Close D l x y) {f} (hf : D.IsMor E ⊤ f) : Close E l (fun s => f (x s)) fun s => f (y s) := by
  obtain ⟨ρ, hρ, a, b⟩ := h.bdd
  obtain ⟨r, hr, H⟩ := hf.rad_le hρ
  exact .intro hr (a.mono fun _ => H _) (b.mono fun _ => H _) fun i a => h.tendsto (hf i a)
theorem Close.prod {x' y' : S → Y} (h : Close D l x y) (h' : Close E l x' y') : Close (D.prod E) l (fun s => (x s, x' s)) fun s => (y s, y' s) :=
  Sum.rec h h'
theorem Close.origin {o : X} (ho : D.rad o = 0) (h : Tendsto (fun s => D.rad (x s)) l (𝓝 0)) : Close D l x fun _ => o := by
  refine .intro one_half_lt_one (h.eventually_le_const one_half_pos) (by simp [ho]) fun i a => ?_
  by_cases ha : a = 0
  · simpa [ha] using tendsto_const_nhds
  have := (squeeze_zero (fun _ => norm_nonneg _) (fun s => Ser.norm_T_le (x s) i) h).rpow_const (.inr (Ser.exponent_nonneg₂ a))
  rw [Real.zero_rpow (by simpa)] at this
  rw [chr_eq_zero (rad_eq_zero.1 ho i), if_neg ha]
  exact tendsto_zero_iff_norm_tendsto_zero.2 (this.congr fun s => by rw [sub_zero, norm_addChar _ a])

variable (D E) in
structure IsFam (f : T → X → Y) : Prop where
  mor : ∀ t, D.IsMor E ⊤ (f t)
  close : ∀ t, ∀ ρ < 1, Close E (𝓝 t ×ˢ 𝓟 {x | D.rad x ≤ ρ}) (fun s => f s.1 s.2) fun s => f t s.2

namespace IsFam
theorem map {f : T → X → Y} {g} (h : IsFam D E f) (hg : E.IsMor G ⊤ g) : IsFam D G fun t x => g (f t x) :=
  ⟨fun t => hg.comp (h.mor t), fun t ρ hρ => (h.close t ρ hρ).map hg⟩
theorem const {f} (h : D.IsMor E ⊤ f) : IsFam D E fun _ : T => f := map (f := fun _ => id) ⟨fun _ => isMor_id, fun _ _ hρ =>
  .intro hρ (tendsto_principal.1 tendsto_snd) (tendsto_principal.1 tendsto_snd) fun _ _ => by simpa using tendsto_const_nhds⟩ h
theorem prod {f : T → X → Y} {g} (h : IsFam D E f) (k : IsFam D G g) : IsFam D (E.prod G) fun t x => (f t x, g t x) :=
  ⟨fun t => (h.mor t).prod (k.mor t), fun t ρ hρ => (h.close t ρ hρ).prod (k.close t ρ hρ)⟩
theorem pi {f : T → X → J → Λ.B1.X} (h : ∀ j, IsFam D Λ.B1.D fun t x => f t x j) : IsFam D (LegDisc Λ J) f :=
  ⟨fun t j => (h j).mor t 0, fun t ρ hρ j => (h j).close t ρ hρ 0⟩
theorem isContFam [Nonempty Y] {f : T → X → Y} (h : IsFam D E f) : IsContFam (fun t => Hol.pull D E (f t)) (spec D) := fun t₀ V hV c s ε hε => by
  obtain ⟨ρ, hρ, H⟩ := exists_rad (eventually_ball hV c)
  filter_upwards [eventually_prod_principal_iff.1 (NormedAddGroup.tendsto_nhds_zero.1 ((h.close t₀ ρ hρ.2).tendsto (Hol.mem E s)) _ (half_pos hε))]
    with t ht x hx
  exact (H hx _ _ fun y hy => by rw [map_sub, Hol.ev_pull (h.mor _), Hol.ev_pull (h.mor _)]; exact (ht y hy).le).trans_lt (half_lt_self hε)
theorem of_shrink {k : Type} [NormedField k] [AddCommGroup Y] [Module k Y] (add : (E.prod E).IsMor E ⊤ fun y => y.1 + y.2)
    (smul : ∀ a : k, E.IsMor E ⊤ (a • ·)) {a : T → k} (ha : Continuous a) {f} (hf : D.IsMor E ⊤ f)
    (h : ∀ (l : Filter (T × X)) (a : _ → k) (y : _ → Y) ρ, Tendsto a l (𝓝 0) → ρ < 1 → (∀ᶠ s in l, E.rad (y s) ≤ ρ) →
      Tendsto (fun s => E.rad (a s • y s)) l (𝓝 0)) (zero : E.rad 0 = 0) : IsFam D E fun t x => a t • f x := by
  refine ⟨fun t => (smul _).comp hf, fun t ρ hρ => ?_⟩
  obtain ⟨r, hr, H⟩ := hf.rad_le hρ
  simpa [sub_smul] using (((const ((smul (a t)).comp hf)).close t ρ hρ).prod (.origin zero (h _ (fun s => a s.1 - a t) (fun s => f s.2) r
    (tendsto_sub_nhds_zero_iff.2 ((ha.tendsto t).comp tendsto_fst)) hr ((tendsto_principal.1 tendsto_snd).mono fun s => H _)))).map add
theorem lin {A : T → Matrix κ μ (Q2 p)} (hA : Continuous A) {f} (hf : D.IsMor (𝔈.disc μ) ⊤ f) : IsFam D (𝔈.disc κ) fun t x => 𝔈.lin (A t) (f x) := by
  suffices h : ∀ i (s : Finset μ), IsFam D 𝔈.D fun t x => ∑ j ∈ s, A t i j • f x j from
    ⟨fun t i => (h i _).mor t (), fun t ρ hρ i => (h i _).close t ρ hρ ()⟩
  intro i s
  have add := 𝔈.add_mor.mono le_top
  induction s using Finset.cons_induction with
  | empty => exact const (mor_const 0)
  | cons j s _ ih =>
    simp only [Finset.sum_cons]
    exact ((of_shrink add (fun k => (𝔈.smul_mor k).mono le_top) (hA.matrix_elem i j) (f := (f · j)) (fun _ => hf j)
      (fun _ _ _ _ => LocalModelAction.tendsto_rad_smul 𝔈) (LocalModelAction.rad_zero 𝔈)).prod ih).map add
end IsFam

theorem rad_smul_le {k : K} (h : ‖k‖ ≤ 1) (y : Λ.B1.X) : Λ.B1.D.rad (k • y) ≤ Λ.B1.D.rad y := by
  by_cases k0 : k = 0
  · rw [k0, zero_smul, Λ.B1.rad_zero]; exact norm_nonneg _
  obtain ⟨n, hn⟩ := LF.exists_pow Λ.U.ne Λ.U.lt Λ.U.max k0 h
  rw [← div_mul_cancel₀ k (pow_ne_zero n Λ.U.ne), mul_smul, Λ.T.rad_unit (by rw [norm_div, norm_pow, ← hn, div_self (norm_ne_zero_iff.2 k0)])]
  clear hn
  induction n with
  | zero => simp
  | succ n ih =>
    refine le_trans ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (Fin.forall_fin_one.2 ?_)) ih
    rw [pow_succ', mul_smul, (Λ.T.isShift Λ.T.pos).1, norm_pow]
    exact (pow_le_of_le_one (norm_nonneg _) (Λ.B1.D.lt _ _).le (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)).trans (Ser.norm_T_le _ _)
theorem shrink (n : ℕ) : ∀ᶠ k in 𝓝 (0 : K), ∀ y, Λ.B1.D.rad (k • y) ≤ Λ.B1.D.rad y ^ 2 ^ n := by
  induction n with
  | zero => exact (tendsto_norm_zero.eventually_le_const one_pos).mono fun k h y => by simpa using rad_smul_le h y
  | succ n ih =>
    obtain ⟨m, h⟩ := Λ.B1.contract _ Λ.U.lt
    filter_upwards [((continuous_const_mul (Λ.U.π ^ m)⁻¹).tendsto' 0 0 (mul_zero _)).eventually ih] with a ha x
    have := (h _).trans (pow_le_pow_left₀ (norm_nonneg _) (ha x) 2)
    rwa [smul_smul, mul_inv_cancel_left₀ (pow_ne_zero _ Λ.U.ne), ← pow_mul] at this
theorem IsFam.smul {a : T → K} (ha : Continuous a) {f} (hf : D.IsMor Λ.B1.D ⊤ f) : IsFam D Λ.B1.D fun t x => a t • f x := by
  refine .of_shrink (Λ.B1.add_mor.mono le_top) (fun k => mor_smul k isMor_id) ha hf (fun l a y ρ ha hρ hy => ?_) Λ.B1.rad_zero
  refine tendsto_order.2 ⟨fun _ h => .of_forall fun _ => h.trans_le (norm_nonneg _), fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hρ
  filter_upwards [ha.eventually (shrink (Λ := Λ) n), hy] with s h k
  exact (((h _).trans (pow_le_pow_of_le_one (norm_nonneg _) (k.trans hρ.le) n.lt_two_pow_self.le)).trans (pow_le_pow_left₀ (norm_nonneg _) k n)).trans_lt hn
theorem IsFam.legGrp {f} (hf : D.IsMor (LegDisc Λ J) ⊤ f) : IsFam D (LegDisc Λ J) fun (γ : LegGrp K J) x j => (γ.u j : K) • f x (γ.w j) := by
  refine ⟨fun γ => (isMor_smul_perm_legDisc γ.u γ.w).comp hf, fun γ ρ hρ j => ?_⟩
  have h := (IsFam.smul (a := fun γ : LegGrp K J => γ.u j) (Units.continuous_val.comp ((continuous_apply j).comp LegGrp.continuous_u))
    ((mor_legAt (γ.w j)).comp hf)).close γ ρ hρ 0
  have e := (LegGrp.isLocallyConstant_w.eventually_eq γ).prod_inl (𝓟 {x | D.rad x ≤ ρ})
  exact ⟨h.1.mono fun r h => (h.and e).mono fun s k => by simp only [k.2]; exact k.1, fun a => (h.2 a).congr' (e.mono fun s k => by simp only [k]; rfl)⟩
end PerfectoidCovers
open PerfectoidCovers

variable (Λ J) in
@[simps] def rhoP : LegGrp K J →* Hol (LegDisc Λ J) →ₐ[ℂ_[p]] Hol (LegDisc Λ J) := ⟨⟨fun γ => monomialPullback Λ γ.u γ.w, actP_one⟩, fun _ _ => (actP_comp ..).symm⟩
variable (Λ N) in
@[simps] def rhoL : LegGrp K (LegIndex F N) →* Hol (MatrixLegDisc Λ N) →ₐ[ℂ_[p]] Hol (MatrixLegDisc Λ N) := ⟨⟨fun γ => actLegFactor Λ γ.u γ.w, actLegFactor_one⟩, fun _ _ => (actLegFactor_comp ..).symm⟩

theorem IsContFam.comp {R S T' : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S] [TopologicalSpace T'] {Z}
    {ρ : T → R →ₐ[ℂ_[p]] S} (h : IsContFam ρ Z) {f : T' → T} (hf : Continuous f) : IsContFam (fun t => ρ (f t)) Z :=
  fun t V hV c s ε hε => (hf.tendsto t).eventually (h (f t) V hV c s ε hε)
theorem isContFam_actE : IsContFam (dilationPullback Λ) (spec _) := (IsFam.smul continuous_id Disc.isMor_id).isContFam
theorem isContFam_legDiscAction : IsContFam (rhoP Λ J) (spec _) := (IsFam.legGrp Disc.isMor_id).isContFam
theorem isContFam_matrixLegDiscAction : IsContFam (rhoL Λ N) (spec _) := ((IsFam.const Disc.isMor_fst).prod (.legGrp Disc.isMor_snd)).isContFam
theorem isContFam_actP : IsContFam (fun u : J → Kˣ => monomialPullback Λ u 1) (spec _) := ((isContFam_legDiscAction (Λ := Λ) (J := J)).comp LegGrp.isClosedEmbedding_inl.continuous :)
theorem isContFam_actLegFactor : IsContFam (fun u : LegIndex F N → Kˣ => actLegFactor Λ u 1) (spec _) := ((isContFam_matrixLegDiscAction (Λ := Λ) (N := N)).comp LegGrp.isClosedEmbedding_inl.continuous :)
section
variable {g h : T → GL (Fin N) K} (hg : Continuous g) (hh : Continuous h)
include hg hh
theorem PerfectoidCovers.continuous_mulMat : Continuous fun t => F.mulMat (g t).1 (h t).1 := (Units.continuous_val.comp (F.continuous_mulGL.comp (hg.prodMk hh)) :)
theorem isContFam_actY : IsContFam (fun t => twoSidedMulPullback F (g t) (h t)) (spec _) := (IsFam.lin (continuous_mulMat hg hh) Disc.isMor_id).isContFam
theorem isContFam_actMatrixFactor : IsContFam (fun t => actMatrixFactor Λ (g t) (h t)) (spec _) :=
  ((IsFam.lin (continuous_mulMat hg hh) Disc.isMor_fst).prod (.const Disc.isMor_snd)).isContFam
end
theorem eventually_actY_sub_lt {V} (hV : V ⊆ spec (MatrixDisc F N)) (hc : IsCompact V) (s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ γ : GL (Fin N) K × GL (Fin N) K in 𝓝 1, ∀ x ∈ V, x (twoSidedMulPullback F γ.1⁻¹ γ.2 s - s) < ε := by
  simpa [actY_one] using isContFam_actY continuous_fst.inv continuous_snd 1 V hV hc s ε hε
theorem eventually_actMatrixFactor_sub_lt {V} (hV : V ⊆ spec (MatrixLegDisc Λ N)) (hc : IsCompact V) (s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ γ : GL (Fin N) K × GL (Fin N) K in 𝓝 1, ∀ x ∈ V, x (actMatrixFactor Λ γ.1⁻¹ γ.2 s - s) < ε := by
  simpa [actMatrixFactor_one] using isContFam_actMatrixFactor continuous_fst.inv continuous_snd 1 V hV hc s ε hε

theorem continuousOn_gap (i j : J) : ContinuousOn (fun a : K × Pt p _ => a.2 (gap Λ i j a.1)) (.univ ×ˢ spec _) := by
  have h : IsFam (LegDisc Λ J) Λ.B1.D fun (k : K) y => y i - k • y j :=
    ((IsFam.const (mor_legAt i)).prod (.smul continuous_id (mor_legAt j))).map (mor_sub Disc.isMor_fst Disc.isMor_snd)
  refine ((Pt.continuous_val (Hol.coord _ 0 1)).comp_continuousOn (h.isContFam.continuousOn (isSpace_spec _))).congr fun a _ => congrArg a.2 ?_
  ext; simp [Hol.ev_pull (mor_gap i j a.1)]
theorem mem_apart_iff {x} : x ∈ Apart Λ J ↔ x ∈ NonzeroLegsLocus Λ J ∧ ∀ i j, i ≠ j → ∀ k : K, ‖k‖ ≤ 1 → x (gap Λ i j k) ≠ 0 := by
  refine and_congr_right fun hx => ⟨fun h i j ne k _ => ?_, fun h i j ne u => (le_total ‖(u : K)‖ 1).elim (h i j ne u) fun hu e =>
    h j i ne.symm _ (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hu) (gap_symm hx.1 u.ne_zero e)⟩
  by_cases k0 : k = 0
  · rw [k0, gap_zero]; exact hx.2 i
  · exact h i j ne (.mk0 k k0)
theorem PerfectoidCovers.openIn_of_nhds {U Z : Set T} (le : U ⊆ Z) (h : ∀ x ∈ U, U ∈ 𝓝[Z] x) : OpenIn U Z :=
  ⟨{x | ∀ᶠ y in 𝓝 x, y ∈ Z → y ∈ U}, isOpen_setOf_eventually_nhds,
    Set.ext fun x => ⟨fun hx => ⟨le hx, eventually_nhdsWithin_iff.1 (h x hx)⟩, fun hx => hx.2.self_of_nhds hx.1⟩⟩
theorem openIn_apart (J : Type) [Fintype J] : OpenIn (Apart Λ J) (spec _) := by
  refine openIn_of_nhds (fun _ h => h.1.1) fun x hx => eventually_nhdsWithin_iff.2 ?_
  have (i j) (ne : i ≠ j) : ∀ᶠ y in 𝓝 x, ∀ k ∈ Metric.closedBall (0 : K) 1, y ∈ spec _ → y (gap Λ i j k) ≠ 0 :=
    (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun k hk =>
      ((continuous_swap.tendsto (x, k)).eventually (eventually_nhdsWithin_iff.1 ((continuousOn_gap i j (k, x) ⟨trivial, hx.1.1⟩).eventually_ne
        ((mem_apart_iff.1 hx).2 i j ne k (mem_closedBall_zero_iff.1 hk))))).mono fun a h m => h ⟨trivial, m⟩
  simp only [← eventually_all] at this
  filter_upwards [this, eventually_all.2 fun j => (Pt.continuous_val _).continuousAt.eventually_ne (hx.1.2 j)] with y a b m
  exact mem_apart_iff.2 ⟨⟨m, b⟩, fun i j ne k hk => a i j ne k (mem_closedBall_zero_iff.2 hk) m⟩
theorem isSpace_apart : IsSpace (Apart Λ J) := (isSpace_spec _).openIn (openIn_apart J)
theorem isSpace_legged : IsSpace (NonzeroLegsLocus Λ J) := (isSpace_spec _).openIn (openIn_legged J)
end ArtinSoluble.L.BerkovichSpaces
