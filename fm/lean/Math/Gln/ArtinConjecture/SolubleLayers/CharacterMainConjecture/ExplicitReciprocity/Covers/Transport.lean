import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Families.Operators
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Reciprocity.Statement
noncomputable section
open Filter Topology
namespace ArtinSoluble.C.Rec.Cover.Iso
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K]
  {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢]
  {ι : Type} [Fintype ι] [DecidableEq ι] {G G' : Cover p K ι} (e : G.Iso G') {I : ι → Emb p K} {v : G.X} {k : Emb p K → ℤ}

def inverse : G'.Iso G := ⟨e.1.symm, e.mor_symm, e.mor, fun τ =>
  let ⟨c, a, b, h⟩ := e.q_eq τ
  ⟨c⁻¹, inv_mem_Wf a, inv_ne_zero b, fun x => by rw [eq_inv_mul_iff_mul_eq₀ b, ← h, e.1.apply_symm_apply]⟩⟩

theorem isAdic : G.D.IsAdic G'.D e.1 := e.mor.isAdic e.mor_symm e.1.symm_apply_apply

def pull : M p ι →L[ℂ_[p]] M p ι := G.D.pull G'.D e.1

theorem pull_pull (α) : e.inverse.pull (e.pull α) = α := by
  have := e.isAdic.pull_comp e.inverse.isAdic
  rw [show ⇑e.1 ∘ ⇑e.inverse.1 = id from funext e.1.apply_symm_apply, Disc.pull_id] at this
  exact (DFunLike.congr_fun this α).symm

theorem pull_act {a : K} (ha : a ≠ 0) (α) : e.pull (G'.act a α) = G.act a (e.pull α) := by
  have := e.isAdic.pull_comp (G.isAdic ha)
  rw [show ⇑e.1 ∘ (a • ·) = (a • ·) ∘ ⇑e.1 from funext (e.1.map_smul a), (G'.isAdic ha).pull_comp e.isAdic] at this
  exact DFunLike.congr_fun this α

theorem pull_cob {U : Unif p K} {c α} (h : α ∈ G'.cob U c) : e.pull α ∈ G.cob U c := by
  obtain ⟨β, rfl⟩ := (Ops.mem_cob _ U).1 h
  exact (Ops.mem_cob _ U).2 ⟨e.pull β, by rw [map_sub, map_smul, e.pull_act U.ne]⟩

theorem pull_frac (z : P.Roots p) {Ψ} (h : G.FractionHypotheses I v Ψ k) (h' : G'.FractionHypotheses I (e.1 v) Ψ k) :
    e.pull ((∏ τ, G'.per z (e.1 v) τ ^ k τ) • G'.frac I (e.1 v) Ψ k) = (∏ τ, G.per z v τ ^ k τ) • G.frac I v Ψ k := by
  choose c hW c0 hc using e.q_eq
  have per (τ) : G'.per z (e.1 v) τ = c τ * G.per z v τ :=
    G'.per_comp G (ψ := id) e.mor (Disc.const_mem (hW τ)) (fun _ _ => Disc.T_mem _ _) (hc τ) (c0 τ)
  simp only [per, mul_zpow, Finset.prod_mul_distrib]
  rw [mul_comm, ← smul_smul, map_smul, map_smul]
  congr 1
  let d (i) := c (I i) ^ (k (I i)).toNat
  let B : Matrix ι ι (G.X → ℂ_[p]) := .diagonal fun i _ => d i
  have ef (i x) : (G'.q (I i) ^ (k (I i)).toNat) (e.1 x) = d i * (G.q (I i) ^ (k (I i)).toNat) x := by simp [hc, d, mul_pow]
  have eB : (fun i => (G'.q (I i) ^ (k (I i)).toNat) ∘ e.1) = B.mulVec fun i => G.q (I i) ^ (k (I i)).toNat := by
    funext i x; rw [Matrix.mulVec_diagonal]; exact ef i x
  have ok := h.toDisc
  have ok' := h'.toDisc
  have mid : G.D.FractionHypotheses (fun i => (G'.q (I i) ^ (k (I i)).toNat) ∘ e.1) (fun a : K => a • v) Ψ ((∏ τ, G'.q τ ^ (-k τ).toNat) ∘ e.1)
      ((∏ τ ∈ (Finset.univ.image I)ᶜ, G'.q τ ^ (k τ).toNat) ∘ e.1) :=
    ⟨{ ok.1 with
      mem := fun i => e.isAdic.1.comp_mem (ok'.1.mem i)
      zero := fun i a => (ef i _).trans (mul_eq_zero_of_right _ (ok.1.zero i a))
      near := fun ρ hρ U hU H => ok.1.near ρ hρ U hU fun i => by
        simpa only [Function.comp, ef, inv_mul_cancel_left₀ (show d i ≠ 0 from pow_ne_zero _ (c0 _)), mul_zero] using (H i).const_mul (d i)⁻¹ },
      ok.2, ok.3, e.isAdic.1.comp_mem ok'.num, e.isAdic.1.comp_mem ok'.den, fun a ha => by
        rw [Function.comp_apply, map_smul]; exact ok'.ne a ha⟩
  rw [pull, frac, ok'.pull_frac (s := id) (v' := fun a : K => a • v) e.isAdic (funext fun a => e.1.map_smul a v) mid,
    ← Disc.mul_const (D := G.D), Function.comp_id, mid.mul_frac (Disc.const_mem trivial)]
  rw [eB] at mid ⊢
  refine ok.frac_congr (fun i j => ?_) { mid with num := mul_mem (Disc.const_mem trivial) mid.num } ?_
  · simp only [B, Matrix.diagonal_apply]; split_ifs; exacts [Disc.const_mem trivial, zero_mem _]
  refine (congrArg (· ∈ _) (sub_eq_zero.2 (funext fun x => ?_))).mpr (Submodule.zero_mem _)
  have : (∏ τ, c τ ^ k τ) * ∏ τ, c τ ^ (-k τ).toNat = (∏ i, d i) * ∏ τ ∈ (Finset.univ.image I)ᶜ, c τ ^ (k τ).toNat := by
    rw [← Finset.prod_image (f := fun τ => c τ ^ (k τ).toNat) h.base.inj.injOn, Finset.prod_mul_prod_compl, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun τ _ => ?_
    simp only [← zpow_natCast, ← zpow_add₀ (c0 τ)]; congr 1; omega
  simp only [B, Matrix.det_diagonal, Pi.mul_apply, Function.comp_apply, Finset.prod_apply, Pi.pow_apply, hc, mul_pow, Finset.prod_mul_distrib]
  rw [← mul_assoc, this]; ring

theorem isY {A : Ab K 𝒢} {z U y} (h : A.IsReciprocityClassMap z U G' y) (hb : ∀ I, Function.Injective I → ∃ v, G'.IsBase I v) :
    A.IsReciprocityClassMap z U G fun χ => e.pull.toLinearMap.compAlternatingMap (y χ) := by
  refine ⟨fun χ a b H => congrArg e.pull (h.congr χ a b H), fun a H => ?_, fun s v hv => ?_, fun g hg => ?_⟩
  · obtain ⟨α, hα, eq⟩ := h.integral a H
    exact ⟨_, Ops.over_mem (e.isAdic.isOver e.mor) hα, fun χ r => congrArg e.pull (eq χ r)⟩
  · have hv' : G'.IsBase (emb K ∘ s) (e.1 v) := by
      obtain ⟨w, hw⟩ := hb _ hv.inj
      obtain ⟨a, ha⟩ := hw.zeros.exists_eq (x := e.1 v) fun i => by
        obtain ⟨c, -, -, hc⟩ := e.q_eq ((emb K ∘ s) i)
        exact (hc v).trans (mul_eq_zero_of_right _ (by simpa using hv.zeros.zero i 1))
      have ha : e.1 v = a • w := by first | exact ha | exact ha.symm
      rw [ha]
      exact hw.smul fun a0 => one_ne_zero (hv.zeros.inj (a₁ := 1) (a₂ := 0) (by simpa [a0] using ha))
    obtain ⟨a, ha⟩ := h.recip s _ hv'
    refine ⟨a, fun χ k c r H => ?_⟩
    have := e.pull_cob (ha χ k c r H)
    rwa [map_sub, map_smul, F, e.pull_frac z (hv.fractionHypotheses_smooth H.wts fun i => (H.exp i).1) (hv'.fractionHypotheses_smooth H.wts fun i => (H.exp i).1)] at this
  · obtain ⟨ν, h1, h2, h3⟩ := h.split g hg
    exact ⟨fun χ => ν χ ∘L e.inverse.pull, fun α hα => h1 _ (Ops.over_mem (e.inverse.isAdic.isOver e.inverse.mor) hα),
      fun χ α hα => h2 χ _ (e.inverse.pull_cob hα), fun χ c r H => (congrArg (ν χ) (e.pull_pull _)).trans (h3 χ c r H)⟩

end ArtinSoluble.C.Rec.Cover.Iso
