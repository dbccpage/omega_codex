import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.PolarParts.IntegralMap
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.PolarParts.AnnulusResidue
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Radical.Main
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Covers.Statement
noncomputable section
open Filter Matrix
namespace ArtinSoluble.C.Rec
variable {p : ℕ} [Fact p.Prime]

set_option maxHeartbeats 800000 in
open Disc Sczech in
theorem Iota.Setup.rel_of_shell {n : ℕ} {X Y : Type} {D : Disc p (Fin 1 ⊕ Fin (n + 1)) X} {E : Disc p (Fin (n + 2)) Y}
    {R : Subring ℂ_[p]} [IsRingOfIntegersOfClosed R] {σ} (S : Setup D E R σ) {f : Fin (n + 2) → E.hol} {g e : E.hol} {α β}
    (hα : E.IsRes (fun i => f i) g α) (he : (e - 1) * g ∈ Ideal.span (Set.range f))
    (H : ∀ᶠ ρ in Rad.radiiTendToOne _,
      (∃ θ : D.hol, θ ≠ 0 ∧ (∀ i, D.ord ρ θ (.inr i) = 0 ∧ D.ord (S.ϕ.rad ρ) θ (.inr i) = 0) ∧
        S.lift e * θ ∈ Ideal.span (Set.range (S.lift ∘ f))) ∧
      ∀ (h : E.hol) (s : Fin (n + 2) → D.hol) (A : Matrix (Fin (n + 2)) (Fin (n + 2)) D.hol),
        (h - 1) * g ∈ Ideal.span (Set.range f) → (∀ i, S.lift h * s i = A.mulVec (S.lift ∘ f) i) → (∀ i, s i ≠ 0) →
        (∀ i l, i ≠ Fin.succ l → D.ord ρ (s i) (.inr l) = 0 ∧ D.ord (S.ϕ.rad ρ) (s i) (.inr l) = 0) →
        (∀ l, D.ord ρ (s (.succ l)) = D.ord (S.ϕ.rad ρ) (s (.succ l))) →
        D.polar ρ ↑(S.lift g * A.det) ↑(∏ i, s i) - D.polar (S.ϕ.rad ρ) ↑(S.lift g * A.det) ↑(∏ i, s i) - β ∈ S.Z) :
    S.Rel α β := by
  have ideal (f : Fin (n + 2) → E.hol) (u) : u ∈ E.ideal (fun i => (f i).1) ↔ ∃ v ∈ Ideal.span (Set.range f), v.1 = u := by
    simp only [Disc.ideal, Submodule.mem_span_range_iff_exists_fun, exists_exists_eq_and]
    simp [Subring.smul_def]
  obtain ⟨-, -, P, h, A, hP, hA, h1, e1, h2, rfl⟩ := hα
  obtain ⟨A, rfl⟩ := exists_matrix hA
  obtain ⟨P, rfl⟩ : ∃ Q : _ → E.hol, (fun i => (Q i).1) = P := ⟨fun i => ⟨_, mem_hol (hP.1 i)⟩, rfl⟩
  obtain ⟨h, h3, rfl⟩ : ∃ v : E.hol, v - 1 ∈ Ideal.span (Set.range P) ∧ v.1 = h := by
    obtain ⟨v, a, b⟩ := (ideal _ _).1 h1
    exact ⟨v + 1, by simpa using a, by simp [b]⟩
  replace e1 : A *ᵥ f = h • P := funext fun i => Subtype.ext ((congrFun (coe_mulVec A f) i).trans (e1 i).symm)
  have span {f P : Fin (n + 2) → E.hol} {u g} (hu : u ∈ Ideal.span (Set.range P)) (h : ∀ i, g * P i ∈ Ideal.span (Set.range f)) :
      u * g ∈ Ideal.span (Set.range f) := by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hu
    rw [Finset.sum_mul]; exact sum_mem fun i _ => by rw [mul_assoc, mul_comm _ g]; exact Ideal.mul_mem_left _ _ (h i)
  have hh : (h - 1) * g ∈ Ideal.span (Set.range f) := span h3 fun i => by
    obtain ⟨v, a, b⟩ := (ideal _ _).1 (h2 i)
    rwa [show v = g * P i from Subtype.ext b] at a
  obtain ⟨s, x, hx⟩ := S.exists_loop IsRingOfIntegersOfClosed.le hP hP.1
  refine ⟨P, g * A.det + (e ^ (n + 2) - 1) * g * A.det, hP, ?_, val_of_loop hx ?_⟩
  · have : (e ^ (n + 2) - 1) * g * A.det ∈ Ideal.span (Set.range P) :=
      span (Ideal.mem_of_dvd _ (mul_dvd_mul_right (sub_one_dvd_pow_sub_one _ _) _) he) fun i => by
        have : A.det • f = A.adjugate *ᵥ (h • P) := by rw [← e1, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
        rw [show A.det * f i = _ from congrFun this i, mulVec, dotProduct]
        exact sum_mem fun k _ => Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩))
    generalize (e ^ (n + 2) - 1) * g * A.det = u at this
    have := (hP.norm_le_iff u.2 0).2 ⟨0, zero_mem _, (ideal _ _).2 ⟨u, this, by simp⟩⟩
    rw [norm_zero, norm_le_zero_iff] at this
    rw [Subring.coe_add, hP.isFin.add_mul (g * A.det).2 u.2, this, add_zero, ← coe_det]; rfl
  have wt {b} (hb : b ⬝ᵥ S.up ∘ P = 1) : b ᵥ* A.map S.up ⬝ᵥ S.up ∘ f = S.up h := by
    have : A.map S.up *ᵥ S.up ∘ f = S.up h • S.up ∘ P := by funext i; rw [← S.up.map_mulVec, e1]; simp
    rw [← dotProduct_mulVec, this, dotProduct_smul, hb, smul_eq_mul, _root_.mul_one]
  let t (i) := s i ᵥ* A.map S.up
  have ht (i) : t i ⬝ᵥ S.up ∘ f = S.up h := wt (hx.left i).1
  have fr : S.ϕ.fr t = fun i => S.ϕ.fr s i ᵥ* A.map S.up := by funext i k; simp [t, Aut.fr, vecMul, dotProduct, hom_up]
  have upm (T) (u) : S.up u ∈ fracs ⊤ T := meromorphic_ofHol_mem_fracs (S.lift u).2
  choose F hF B hB using fun i => exists_common (R := ⊤) (b := t i) 
    (vecMul_mem (fun l => monics_mono ((hx.left i).2 l) le_top le_rfl) fun _ _ => upm _ _)
  choose o ho o0 using id hF
  have hord := eventually_all.2 fun i => ((ho i).eventually (F i).2).2
  filter_upwards [H, hord, S.ϕ.tendsto.eventually hord, path_eventually hx] with ρ ⟨⟨θ, θ0, θ1, θ2⟩, H⟩ o1 o2 path
  obtain ⟨a, ha : a ⬝ᵥ S.lift ∘ f = _⟩ := Ideal.mem_span_range_iff_exists_fun.1 θ2
  have s0 : ∀ i, (Fin.cons θ F : Fin (n + 2) → D.hol) i ≠ 0 := Fin.cases θ0 fun i => ne_of_monics (hF i)
  replace H := H (h * e) (Fin.cons θ F) (.of (Fin.cons (S.lift h • a) fun i => S.lift e • B i))
    (by convert add_mem hh (Ideal.mul_mem_left _ h he) using 1; ring)
    (Fin.cases (by change _ * θ = (S.lift h • a) ⬝ᵥ _; rw [smul_dotProduct, ha, map_mul, smul_eq_mul, mul_assoc]) fun i => by
      change _ * F i = (S.lift e • B i) ⬝ᵥ _
      apply meromorphic_ofHol_injective
      simp only [smul_dotProduct, smul_eq_mul, map_mul, RingHom.map_dotProduct, ← hB, mer_lift_eq_up]
      rw [show t i ⬝ᵥ mer D ∘ S.lift ∘ f = _ from ht i]; ring) s0
    (Fin.cases (fun l _ => θ1 l) fun i l hl => by
      rw [Fin.cons_succ, o1, o2, and_self]; exact o0 i _ ⟨l, fun e => hl (congrArg _ (Eq.symm e)), rfl⟩)
    fun l => (o1 l).trans (o2 l).symm
  obtain ⟨c, hc⟩ : ∃ c : _ → MeromorphicField₂ D, mer D θ • c = mer D ∘ a := ⟨_, smul_inv_smul₀ (meromorphic_ofHol_ne_zero θ0) _⟩
  have c1 : c ⬝ᵥ S.up ∘ f = S.up e := by
    have := congrArg (mer D) ha
    rw [RingHom.map_dotProduct, ← hc, smul_dotProduct, map_mul, mul_comm] at this
    exact mul_left_cancel₀ (meromorphic_ofHol_ne_zero θ0) this
  have c2 : S.ϕ.hom ∘ c ⬝ᵥ S.up ∘ f = S.up e := by rw [← S.hom_comp, ← RingHom.map_dotProduct, c1, hom_up]
  have m1 (l k) : c k ∈ reg D ρ l := ⟨θ, ⟨θ0, (θ1 l).1⟩, a k, θ.2, (a k).2, congrFun hc k⟩
  have m2 (l k) : (S.ϕ.hom ∘ c) k ∈ reg D ρ l := by
    obtain ⟨l, rfl⟩ := σ.surjective l
    exact S.ϕ.mem_free (i := .inr l) ⟨θ, ⟨θ0, (θ1 l).2⟩, a k, θ.2, (a k).2, congrFun hc k⟩
  set η := S.up (g * e ^ (n + 1)) * (S.up h * dt c t) with hη
  have frac : mer D (∏ i, (Fin.cons θ F : Fin (n + 2) → D.hol) i) * η = mer D (S.lift g * dt (S.lift h • a) fun i => S.lift e • B i) := by
    rw [Fin.prod_cons, sczechDet_smul, sczechDet_smul_rows, Finset.prod_const, Finset.card_fin, hη]
    simp only [map_mul, map_pow, map_prod, map_borderedDet, ← hc, ← hB, sczechDet_smul, sczechDet_smul_rows, mer_lift_eq_up]
    ring
  have pe (ρ) := pol_eq (ρ := ρ) (Finset.prod_ne_zero_iff.2 fun i _ => s0 i) frac
  unfold dt at pe
  rw [← pe, ← pe] at H
  have path' : Sczech.Path (fun i b => b ⬝ᵥ S.up ∘ f = S.up h ∧ ∀ l ≠ i, ∀ k, b k ∈ reg D ρ l) t (S.ϕ.fr t) (x * S.up A.det) := by
    rw [fr]
    exact path.map (· ᵥ* A.map S.up) 1 (.mulRight (S.up A.det))
      (fun i b hb => ⟨wt hb.1, fun l hl => vecMul_mem (hb.2 l hl) fun _ _ => upm _ _⟩)
      fun b t => by rw [sczechDet_vecMul, S.up.map_det]; rfl
  have k1 := path'.sub_weight (kills ρ (S.lift (g * e ^ (n + 1)))) (fun _ => upm _ _) m2
  have k2 := first_row (P := S.up ∘ f) (kills ρ (S.lift (g * h * e ^ n))) (fun i => (path'.left i).2) (fun l => ht l ▸ upm _ _) m2 m1
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft, mer_lift_eq_up, c1, c2] at k1 k2
  have key : pol D ρ (S.up (g * A.det + (e ^ (n + 2) - 1) * g * A.det) * x) = pol D ρ η - pol D ρ (S.ϕ.tw η) := by
    rw [hη, S.ϕ.tw_mul, S.ϕ.tw_mul, hom_up, hom_up, S.ϕ.tw_bordered_det]
    refine (congrArg _ ?_).trans (k1.symm.trans (congrArg (· - _) ((congrArg _ ?_).trans (k2.symm.trans (congrArg _ ?_))))) <;>
      simp only [map_mul, map_add, map_sub, map_pow, map_one] <;> ring
  rw [key, S.ϕ.pull_pol]
  convert sub_mem H (S.mem (pol D (S.ϕ.rad ρ) η)) using 1
  abel

variable {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] {j : ℕ} {U : Unif p K}
  {L : Cover p K (Fin 1)} {G : Cover p K (Fin (j + 1))} {G' : Cover p K (Fin (j + 2))}

theorem Iota.ppow_nat (n : ℕ) (t : AddChar (PInvertedNaturals p) ℂ_[p]) (b) : t (ppow p n * b) = t b ^ p ^ n := by
  rw [← AddChar.map_nsmul_eq_pow]; congr 1; ext; simp [ppow]; exact .inl rfl

theorem Cover.IsShift.isMono_inv (h : G.IsShift U) : ∃ σ l, G.D.IsMono (U.π⁻¹ • ·) σ l := by
  refine ⟨finRotate _, Fin.snoc (α := fun _ => ℤ) 0 (-U.f), fun x i b => ?_⟩
  conv_rhs => rw [← smul_inv_smul₀ U.ne x]
  induction i using Fin.lastCases with
  | last => rw [finRotate_last, h.zero, ← Iota.ppow_nat]; congr 1; ext; simp [ppow, (Fact.out : p.Prime).ne_zero]
  | cast i => rw [show finRotate _ i.castSucc = i.succ by simp, h.succ]; congr 1; ext; simp [ppow]

theorem Mul.exists_iota (m : Mul L G G') (hL : L.IsShift U) (hG : G.IsShift U)
    (hu : ∀ u : K, ‖u‖ = 1 → ∀ x, L.D.rad (u • x) = L.D.rad x) :
    letI S := (L.D.prod G.D).pull (L.D.prod G.D) (Prod.map (U.π • ·) ((1 : K) • ·))
    letI S' := (L.D.prod G.D).pull (L.D.prod G.D) (Prod.map ((1 : K) • ·) (U.π • ·))
    ∃ ι : M p (Fin (j + 2)) →L[ℂ_[p]] M p (Fin 1 ⊕ Fin (j + 1)), M.IsOver (CompletedUnramifiedIntegers p K) ι ∧
      (∀ α, ι (G'.act U.π α) - S (ι α) ∈ closure (Set.range (S - S'))) ∧
      ∀ (I : Fin (j + 2) → Emb p K) (v : G'.X) (x : Fin (j + 2) → L.X) (y : Fin (j + 2) → G.X), G'.IsBase I v →
        (∀ i, L.IsBase (fun _ => I i) (x i)) → (∀ i, G.IsBase (I ∘ i.succAbove) (y i)) → (∀ i, m.map (x i) (y i) = v) →
      ∀ (χ : K →*₀ ℂ_[p]) (k : Emb p K → ℤ), HasIntegerWeights χ k → (∀ τ, 1 ≤ k τ) →
        letI Ψ := onUnits (smooth χ k)
        ι (G'.frac I v Ψ k) - ∑ i : Fin (j + 2), (-1 : ℂ_[p]) ^ (i : ℕ) •
          (L.frac (fun _ => I i) (x i) Ψ k).tmul (G.frac (I ∘ i.succAbove) (y i) Ψ k) ∈ closure (Set.range (S - S')) := by
  let act (a b : K) := (L.D.prod G.D).pull (L.D.prod G.D) (Prod.map (a • ·) (b • ·))
  have act_mul {a b c d : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (β) : act a b (act c d β) = act (c * a) (d * b) β := by
    simp only [act, mul_smul]
    exact (DFunLike.congr_fun (((L.isAdic hc).prodMap (G.isAdic hd)).pull_comp ((L.isAdic ha).prodMap (G.isAdic hb))) β).symm
  let aut {a : K} {σ l} (ha : a ≠ 0) (h : G.D.IsMono (a • ·) σ l) : Iota.Aut (L.D.prod G.D) (.sumCongr 1 σ) :=
    ⟨Prod.map (U.π • ·) (a • ·), (MulAction.surjective₀ U.ne).prodMap (MulAction.surjective₀ ha), Sum.elim (fun _ => U.f) l,
      fun x => Sum.rec (Fin.forall_fin_one.2 fun b => (hL.zero x.1 b).trans (Iota.ppow_nat _ _ _).symm) (h x.2)⟩
  obtain ⟨σ, l, hσ⟩ := hG.isMono_inv
  let S : Iota.Setup (L.D.prod G.D) G'.D (CompletedUnramifiedIntegers p K) σ :=
    { m := _, mor := m.mor, rad := m.mem_radical hL hG, ϕ := aut (inv_ne_zero U.ne) hσ
      inv := fun x => by simp [aut, U.ne]
      Z := (LinearMap.range (act U.π 1 - act 1 U.π).toLinearMap).topologicalClosure
      closed := isClosed_closure
      mem := fun β => subset_closure ⟨act 1 U.π⁻¹ β, by
        have : act 1 1 = 1 := by simp only [act, one_smul]; exact Disc.pull_id
        simp [act_mul, U.ne, this]; rfl⟩ }
  obtain ⟨ι, h1, h2⟩ := S.exists_map
  refine ⟨ι, h1, fun α => ?_, fun I v x y hv hx hy hxy χ k hχ hk => h2 _ _ ?_⟩
  · have hZ : ∀ β ∈ S.Z, act U.π 1 β ∈ S.Z := fun β h => map_mem_closure (act U.π 1).continuous h (by
      rintro _ ⟨β, rfl⟩; exact ⟨act U.π 1 β, by simp [act_mul, U.ne]⟩)
    refine S.closed.mem_of_tendsto ((ι ∘L G'.act U.π - act U.π 1 ∘L ι).hasSum (M.hasSum_single α))
      (.of_forall fun t => sum_mem fun a _ => ?_)
    obtain ⟨β, -, h⟩ := S.exists_rel a
    have h' : ι (G'.act U.π (.single a)) - act U.π 1 β ∈ S.Z :=
      h2 _ _ (h.pull (aut (l := 0) one_ne_zero fun x i b => by simpa using (Iota.ppow_nat 0 (G.D.T x i) b).symm) (G'.isAdic U.ne)
        (fun x => by simp [S, aut]) (fun x => by simp [S, aut, Prod.map]) hZ)
    rw [map_smul]
    exact S.Z.smul_mem _ (by simpa using sub_mem h' (hZ _ (h2 _ _ h)))
  · obtain ⟨f, g, e, a, b, T, hT, H⟩ := m.exists_shell hL hG hu hv hx hy hxy hχ hk
    refine S.rel_of_shell a b ?_
    filter_upwards [hT, S.ϕ.tendsto hT] with ρ u u'
    obtain ⟨H1, H2⟩ := H ρ u _ u' (congrArg (· * ρ.w (.inl 0)) (zpow_natCast (p : ℝ) U.f))
    refine ⟨H1, fun h s A a b c d e => ?_⟩
    obtain ⟨β, e⟩ := H2 h s A a b c d e
    exact (congrArg (· ∈ S.Z) e).mp (S.mem β)

end ArtinSoluble.C.Rec
