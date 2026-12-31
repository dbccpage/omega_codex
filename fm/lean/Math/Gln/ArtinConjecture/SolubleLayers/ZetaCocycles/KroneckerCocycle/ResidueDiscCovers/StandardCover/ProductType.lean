import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.StandardCover.ProductGroup
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.StandardCover.TensorProducts
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.FractionsExponential
noncomputable section
open Matrix NumberField Filter Topology Function
namespace ArtinSoluble.Z.K.ResidueDiscCover.StandardCover
open C.Rec (Disc M Emb Pole)
open scoped C.Rec.Symb
set_option linter.unusedSectionVars false
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {n J : Type} [Fintype n] [Fintype J]
  (X : CMTypeData k p) {z : P.Roots p}
open ProductGroupLogarithms C.Rec.Disc

theorem exists_equiv {l : J → Leg k X.ι} {t : ∀ j, (l j).LocalFactorType z} (h : Lists (fun j => (l j).toFld) X.conn) (fit : ∀ j, (t j).Fits X.Φ) :
    ∃ θ : (Σ j, Fin (l j).d) ≃ X.Φ, ∀ s, θ s = (l s.1).σ ((t s.1).I s.2) := by
  refine ⟨.ofBijective (fun s => ⟨_, (fit s.1 _).2 ⟨s.2, rfl⟩⟩) ⟨fun ⟨j, a⟩ ⟨j', b⟩ e => ?_, fun σ => ?_⟩, fun _ => rfl⟩
  · simp only [Subtype.mk.injEq] at e
    obtain rfl : j = j' := h.inj ((existsUnique_induces X.ι _).unique (ind _ ((t j).I a)) (e ▸ ind _ _))
    rw [(t j).base.inj (a₁ := a) (a₂ := b) (AlgHom.ext ((l j).onto.forall.2 fun x => by rw [Fld.eq, Fld.eq, e]))]
  obtain ⟨w, i, -⟩ := existsUnique_induces X.ι σ.1
  obtain ⟨j, rfl⟩ := h.range.ge ⟨σ, σ.2, i⟩
  obtain ⟨τ, e⟩ := ((l j).induces _).1 i
  obtain ⟨a, rfl⟩ := (fit j τ).1 (e ▸ σ.2)
  exact ⟨⟨j, a⟩, Subtype.ext e⟩

namespace ProductGroupLogarithms
variable {l : Leg k ι} (t : l.LocalFactorType z) (e : (k →+* ℂ) → ℕ)
def off (τ : Emb p l.K) : ℕ := if ∃ i, t.I i = τ then 0 else e (l.σ τ)

theorem vec_eq (Ψ) : t.vec Ψ e = ((∏ i, ((e (l.σ (t.I i))).factorial : ℂ_[p])) * (∏ i, l.G.per z t.v (t.I i) ^ (e (l.σ (t.I i)) + 1)) *
    ∏ τ, (l.G.per z t.v τ)⁻¹ ^ off t e τ) • l.G.D.frac (fun i => l.G.q (t.I i) ^ (e (l.σ (t.I i)) + 1)) (fun a : l.K => a • t.v) Ψ (∏ τ, l.G.q τ ^ off t e τ) 1 := by
  refine congrArg₂ (· • ·) ?_ (congr (congrArg₂ (l.G.D.frac · _ Ψ ·) ?_ ?_) ?_)
  · rw [← Finset.prod_mul_distrib, ← Finset.prod_image (f := fun τ => (e (l.σ τ)).factorial * l.G.per z t.v τ ^ (e (l.σ τ) + 1)) t.base.inj.injOn,
      ← Fintype.prod_ite_mem (.image _ _), ← Finset.prod_mul_distrib]
    exact Fintype.prod_congr _ _ fun τ => by by_cases h : ∃ i, t.I i = τ <;> simp [off, h, zpow_add_one₀ (t.per_ne τ), pow_succ]
  · simp
  · exact Fintype.prod_congr _ _ fun τ => congrArg _ (by simp only [off]; split_ifs <;> omega)
  · exact Finset.prod_eq_one fun τ h => by simp at h; simp [h]

theorem E_lt (x) : ‖t.E x - 1‖ < 1 := (mem_radical_iff (⟨_, t.E_mem⟩ - 1) x).1 ((mem_radical_iff _ 0).2 (by simp))
end ProductGroupLogarithms

namespace Legs
section
variable (𝔏 : Legs k ι J) (t : ∀ j, (𝔏.l j).LocalFactorType z) (n)
def v : 𝔏.G := fun j => (t j).v
@[simp] theorem pr_v_eq_component_v (j) : 𝔏.pr j (𝔏.v t) = (t j).v := rfl
def assoc : n × (Σ j, Fin (𝔏.l j).d) ≃ Σ a : n × J, Fin (𝔏.l a.2).d := ⟨fun s => ⟨(s.1, s.2.1), s.2.2⟩, fun s => ⟨s.1.1, s.1.2, s.2⟩, fun _ => rfl, fun _ => rfl⟩
def εn : Fin (dim k n) ≃ Σ a : n × J, Fin (𝔏.l a.2).d := (((ix k n).trans (.sigmaEquivProd _ _)).trans (.prodCongr (.refl n) 𝔏.ε)).trans (𝔏.assoc n)
end
variable (𝔏 : Legs k X.ι J) (t : ∀ j, (𝔏.l j).LocalFactorType z)

structure Ok : Prop where
  conn : 𝔏.Q = X.conn
  componentCompatible : ∀ j, (t j).Fits X.Φ
  roots : IsRoots k X.ι z

namespace Ok
variable {X 𝔏 t} (h : Ok X 𝔏 t)
include h

theorem lists : Lists (fun j => (𝔏.l j).toFld) X.conn := ⟨𝔏.inj, h.conn⟩

theorem core (o : Fin (dim k n) ≃ n × X.Φ) : ∃ sg : ℤˣ, ∀ (e : n → (k →+* ℂ) → ℕ) (Ψ : ∀ a : n × J, (𝔏.l a.2).K → ℂ_[p])
    (u : ∀ a : n × J, (𝔏.l a.2).G.X → ℂ_[p]) (b c : ℂ_[p]) {Ψ' : zeroAt (n := n) X.connᶜ → ℂ_[p]} {u' : (n → 𝔏.G) → ℂ_[p]},
    (∀ a, C.Rec.IsSchwartz (Ψ a)) → (∀ a, u a ∈ (𝔏.l a.2).G.D.hol) → (∀ x, Ψ' x = b * ∏ a, Ψ a ((𝔏.l a.2).j (x.1 a.1))) →
    (∀ x, u' x = c * ∏ a, u a (𝔏.pr a.2 (x a.1))) →
    Has (𝔏.grp.ProductDisc n) (fun i => (fun x => 𝔏.q t (o i).2 (x (o i).1)) ^ (e (o i).1 (o i).2 + 1)) (fun a i => a.1 i • 𝔏.v t) Ψ' u'
      ((sg * b * c * ∏ a : n × J, ∏ i, (𝔏.l a.2).G.per z (t a.2).v ((t a.2).I i) ^ (e a.1 ((𝔏.l a.2).σ ((t a.2).I i)) + 1)) •
        tens (𝔏.εn n) fun a => (𝔏.l a.2).G.D.frac (fun i => (𝔏.l a.2).G.q ((t a.2).I i) ^ (e a.1 ((𝔏.l a.2).σ ((t a.2).I i)) + 1))
          (fun x : (𝔏.l a.2).K => x • (t a.2).v) (Ψ a) (u a) 1) := by
  obtain ⟨θ, hθ⟩ := exists_equiv X h.lists h.componentCompatible
  obtain ⟨s, hs⟩ := h.lists.exists_homeo n
  let Θ := (𝔏.assoc n).symm.trans (.prodCongr (.refl n) θ)
  obtain ⟨o, rfl⟩ : ∃ o' : _ ≃ _, o'.trans Θ = o := ⟨o.trans Θ.symm, Equiv.ext (by simp)⟩
  refine ⟨Equiv.Perm.sign (o.trans (𝔏.εn n).symm), fun e Ψ u b c Ψ' u' hΨ hu e1 e2 => ?_⟩
  refine has_tens (𝔏.εn n) (E := fun a : n × J => (𝔏.l a.2).G.D) (D := 𝔏.grp.ProductDisc n) (fun a => ?_) (fun x a => 𝔏.pr a.2 (x a.1)) (fun _ => rfl) s
    (fun x a => by rw [hs]; rfl) o (fun a i => pow_ne_zero _ ((t a.2).per_ne _)) (fun i x => ?_) (by simpa only [hs] using e1) e2
  · exact ⟨(t a.2).base.zeros.pow fun _ => Nat.succ_ne_zero _, (hΨ a).1, (hΨ a).2, hu a, one_mem _, by simp⟩
  · rw [show ((o.trans Θ) i).2.1 = _ from hθ ⟨(o i).1.2, (o i).2⟩, Pi.pow_apply, q_on, mul_pow, inv_pow]; rfl

theorem zeros (o : Fin (dim k n) ≃ n × X.Φ) : (𝔏.grp.ProductDisc n).IsZeros (fun i x => 𝔏.q t (o i).2 (x (o i).1)) fun (a : zeroAt (n := n) X.connᶜ) i => a.1 i • 𝔏.v t := by
  obtain ⟨_, c⟩ := h.core o
  simpa using (c 0 0 1 1 1 (fun _ => ⟨.const 0, .zero⟩) (fun _ => one_mem _) (fun _ => rfl) fun _ => rfl).1.zeros

def ty : CoverType 𝔏.grp X.ι X.Φ X.conn where
  supp := h.conn ▸ 𝔏.supp
  v := 𝔏.v t
  q := 𝔏.q t
  q_mem := 𝔏.q_mem t
  q_smul := 𝔏.q_smul t
  q_v := h.conn ▸ 𝔏.q_v t h.componentCompatible fun _ => rfl
  rank := 𝔏.rank t
  zeros _ _ := h.zeros
  E := ∏ j, (t j).E.compAddMonoidHom (𝔏.pr j)
  E_mem := by rw [AddChar.coe_prod]; exact prod_mem fun j _ => (𝔏.isMor_factorProj j _).comp_mem (t j).E_mem
  E_v a := by
    classical
    have : idem 𝔏.Q = ∑ j, idem {(𝔏.l j).w} := Ad.ev_ext fun w => by
      rw [← Finset.sum_image (f := fun w => idem {w}) 𝔏.inj.injOn]; simp [Ad.ev_idem, Q]
    have e (f : J → Af k) : psi k (∑ j, f j) = ∏ j, psi k (f j) := map_prod (psi k).toMonoidHom (fun j => Multiplicative.ofAdd (f j)) Finset.univ
    simp [← h.conn, this, Finset.sum_mul, e, AddChar.prod_apply, Leg.LocalFactorType.E_v, h.roots _ a]
  E_log x := by
    obtain ⟨θ, hθ⟩ := exists_equiv X h.lists h.componentCompatible
    rw [← Finset.sum_coe_sort, ← θ.sum_comp]
    simp [AddChar.prod_apply, C.Rec.FExp.padicLog_prod₃ _ fun j => E_lt (t j) (𝔏.pr j x), Leg.LocalFactorType.E_log, hθ, q_on, Fintype.sum_sigma, div_eq_inv_mul]
  dense o := by
    obtain ⟨sg, c⟩ := h.core o
    refine dense_tens (𝔏.εn Unit) (h.zeros o) (fun a => (t a.2).dense) fun α m => ?_
    choose Ψ hΨ e using m
    have := c 0 Ψ 1 1 1 hΨ (fun _ => one_mem _) (u' := 1) (fun _ => rfl) (by simp)
    simp only [Pi.zero_apply, zero_add, pow_one, Pi.one_apply, ← e] at this
    exact ⟨_, _, this, by simp [Finset.prod_eq_zero_iff, Leg.LocalFactorType.per_ne]⟩

open Classical ComplexEmbedding in
theorem num (e : (k →+* ℂ) → ℕ) {y : Af k} (hy : ∀ w ∈ X.conn, y w = 0) (x) :
    ∏ s : X.Φ, (padicEmb X.ι (conjugate s.1) y + 𝔏.q t (conjugate s.1) x) ^ e (conjugate s.1) =
      (∏ s with ∀ w ∈ X.conn, ¬ Induces X.ι s w, padicEmb X.ι s y ^ e s) * ∏ j, ∏ τ, 𝔏.q t ((𝔏.l j).σ τ) x ^ off (t j) e τ := by
  let f s := (padicEmb X.ι s y + 𝔏.q t s x) ^ e s
  refine (Finset.prod_coe_sort X.Φ fun s => f (conjugate s)).trans ?_
  rw [Finset.prod_bijective (t := X.Φᶜ) (g := f) conjugate (involutive_conjugate k).bijective (by simp [X.type]) fun _ _ => rfl,
    ← Fintype.prod_ite_mem, ← Finset.prod_compl_mul_prod (.image 𝔏.σ .univ), Finset.prod_image 𝔏.σ_inj.injOn, Fintype.prod_sigma]
  refine congrArg₂ _ (Finset.prod_congr (by ext; simp [← h.conn, off_iff]) fun s m => ?_) (Fintype.prod_congr _ _ fun j => Fintype.prod_congr _ _ fun τ => ?_)
  · replace m := (Finset.mem_filter.1 m).2
    obtain ⟨w, i, -⟩ := existsUnique_induces X.ι s
    simp [show s ∉ X.Φ from fun k => m w ⟨s, k, i⟩ i, f, 𝔏.q_off t ((𝔏.off_iff s).1 (h.conn ▸ m))]
  · obtain ⟨g, -, -, -, b⟩ := padicEmb_spec (ind _ τ)
    by_cases c : ∃ i, (t j).I i = τ <;> simp [f, σ, b, hy _ (h.conn ▸ 𝔏.mem_Q j), h.componentCompatible j τ, off, c]

theorem frac_eq (n : Type) [Fintype n] : ∃ sg : ℤˣ, ∀ P (x : n → Af k) m e, m ≠ 0 → ∀ y ∈ zeroAt X.conn, ResidueDiscCover.frac X h.ty (schwartz P x m) e y =
    (sg : ℤ) • etale X.ι X.conn P x m e y • tens (𝔏.εn n) fun a => (t a.2).vec ((𝔏.l a.2).localSchwartzFactor z ((𝔏.l a.2).w ∈ P) (x a.1) m) (e a.1) := by
  classical
  obtain ⟨θ, hθ⟩ := exists_equiv X h.lists h.componentCompatible
  refine (h.core (X.ord n)).imp fun sg c P x m e m0 y hy => ?_
  have sch (F : Fld k X.ι) P x : C.Rec.IsSchwartz (F.localSchwartzFactor z P x m) := by
    have := FiniteDimensional.proper ℚ_[p] F.K
    have := IsUltrametricDist.of_normedAlgebra ℚ_[p] (L := F.K)
    have : C.Rec.IsSchwartz (F.ball x m) := by
      simp only [Fld.ball, ← dist_eq_norm]
      exact ⟨(LocallyConstant.indicator 1 (IsUltrametricDist.isClopen_closedBall (F.j x) (r := ‖(m : F.K)‖) (by simpa))).2,
        .intro (isCompact_closedBall _ _) fun _ n => Set.indicator_of_notMem n _⟩
    unfold Fld.localSchwartzFactor; split_ifs; exacts [by apply this.fourier, this]
  have := c e (fun a => (𝔏.l a.2).localSchwartzFactor z ((𝔏.l a.2).w ∈ P) (x a.1) m) (fun a => ∏ τ, (𝔏.l a.2).G.q τ ^ off (t a.2) (e a.1) τ) _
    ((∏ i, ∏ s with ∀ w ∈ X.conn, ¬ Induces X.ι s w, padicEmb X.ι s (y i) ^ e i s) * ∏ a : n × J, ∏ τ, ((𝔏.l a.2).G.per z (t a.2).v τ)⁻¹ ^ off (t a.2) (e a.1) τ)
    (u' := fun x => ∏ a : n × X.Φ, (padicEmb X.ι (ComplexEmbedding.conjugate a.2.1) (y a.1) + 𝔏.q t (ComplexEmbedding.conjugate a.2.1) (x a.1)) ^ e a.1 (ComplexEmbedding.conjugate a.2.1))
    (fun _ => sch _ _ _) (fun a => prod_mem fun τ _ => pow_mem (mem_hol ((𝔏.l a.2).G.q_mem τ)) _) (fun a => h.lists.schwartz_add h.roots P x m0 hy a.2)
    fun x => by simp only [Fintype.prod_prod_type, h.num (e _) (hy _), q_on, mul_pow, Finset.prod_mul_distrib, Finset.prod_apply, Pi.pow_apply, mul_assoc]
  refine (congrArg (_ • ·) this.2).trans ?_
  simp only [vec_eq, ContinuousMultilinearMap.map_smul_univ, ← Int.cast_smul_eq_zsmul ℂ_[p], smul_smul]
  refine congrArg (· • _) ?_
  simp only [Fintype.prod_prod_type, ← θ.prod_comp, hθ, Fintype.prod_sigma, etale, Finset.prod_mul_distrib]
  ring

end Ok
end Legs

end ArtinSoluble.Z.K.ResidueDiscCover.StandardCover
